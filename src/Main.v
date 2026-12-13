(* ================================================================= *)
(* ARA 376 — Linguagens formais e autômatos em Coq                    *)
(* Interface: comandos, demo, página-telegrama, gráfico e API JSON,   *)
(* tudo gerado a partir dos valores calculados em Automatos.v.        *)
(* A extração para OCaml (build/nucleo.ml) é ligada ao driver         *)
(* mínimo src/main.ml pelo lançador bin/ara376.                       *)
(* ================================================================= *)

Require Import List Arith Lia Bool String Ascii Extraction.
Require Import Automatos.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.

(* ----------------------------------------------------------------- *)
(* Formatação                                                         *)
(* ----------------------------------------------------------------- *)

Fixpoint digitos (combustivel n : nat) : string :=
  match combustivel with
  | 0 => ""
  | S f =>
      let d := String (ascii_of_nat (48 + n mod 10)) "" in
      if n <? 10 then d else digitos f (n / 10) ++ d
  end.

Definition nat_str (n : nat) : string := digitos (S n) n.

Definition bool_str (b : bool) : string := if b then "sim" else "não".

Definition veredito (b : bool) : string :=
  if b then "ACEITA" else "RECUSA".

Definition simbolo_str (s : nat) : string :=
  match s with
  | 0 => "a"
  | 1 => "b"
  | _ => "?"
  end.

Definition cadeia_str (w : list nat) : string :=
  match w with
  | [] => "ε (vazia)"
  | _ => String.concat "" (map simbolo_str w)
  end.

Definition cadeia_curta (w : list nat) : string :=
  match w with
  | [] => "ε"
  | _ => String.concat "" (map simbolo_str w)
  end.

Definition lista_nat_str (l : list nat) : string :=
  String.concat ", " (map nat_str l).

Definition conjunto_str (s : list nat) : string :=
  "{" ++ lista_nat_str s ++ "}".

Definition trajeto_str (t : list nat) : string :=
  String.concat " → " (map (fun q => "q" ++ nat_str q) t).

Definition trajeto_nfa_str (t : list (list nat)) : string :=
  String.concat " → " (map conjunto_str t).

Definition opcao_cadeia_str (o : option (list nat)) : string :=
  match o with
  | None => "(nenhuma)"
  | Some w => cadeia_curta w
  end.

Definition linhas (l : list string) : string :=
  String.concat "
" l ++ "
".

Definition tabela_dfa (d : DFA) : list string :=
  map (fun q =>
         "  q" ++ nat_str q
         ++ (if dfa_final d q then "* " else "  ")
         ++ "--a--> q" ++ nat_str (passo d q 0)
         ++ "   --b--> q" ++ nat_str (passo d q 1))
      (seq_ate (dfa_n d)).

Definition resumo_dfa (nome : string) (d : DFA) : list string :=
  [nome ++ ": " ++ nat_str (dfa_n d) ++ " estados, inicial q"
   ++ nat_str (dfa_inicial d) ++ ", finais "
   ++ conjunto_str (lista_finais d) ++ "  (* = final)"]
  ++ tabela_dfa d.

Fixpoint regex_str (r : regex) : string :=
  match r with
  | Vazio => "∅"
  | Eps => "ε"
  | Simb s => simbolo_str s
  | Alt r1 r2 => "(" ++ regex_str r1 ++ "|" ++ regex_str r2 ++ ")"
  | Cat r1 r2 => regex_str r1 ++ regex_str r2
  | Estrela r1 =>
      match r1 with
      | Alt _ _ => regex_str r1 ++ "*"
      | Cat _ _ => "(" ++ regex_str r1 ++ ")*"
      | _ => regex_str r1 ++ "*"
      end
  end.

Definition teste_cadeia (d : DFA) (w : list nat) : string :=
  "  " ++ cadeia_curta w ++ "  " ++ veredito (aceita d w)
  ++ "   trajeto " ++ trajeto_str (trajeto d (dfa_inicial d) w).

(* ----------------------------------------------------------------- *)
(* Comandos                                                           *)
(* ----------------------------------------------------------------- *)

Definition texto_dfa : string := linhas (
  ["DFA — a fita passa, o estado fica";
   "";
   "Paridade do número de a's (provado: aceita sse #a é par)"]
  ++ tabela_dfa dfa_paridade ++
  [teste_cadeia dfa_paridade [0;1;0];
   teste_cadeia dfa_paridade [0;1;1];
   teste_cadeia dfa_paridade [];
   "";
   "Termina com abb (estado = maior prefixo de abb que é sufixo)"]
  ++ tabela_dfa dfa_termina_abb ++
  [teste_cadeia dfa_termina_abb [1;0;1;1];
   teste_cadeia dfa_termina_abb [0;1;1;0];
   "  menor cadeia aceita: "
     ++ opcao_cadeia_str (menor_aceita dfa_termina_abb);
   "";
   "Contém aba"]
  ++ tabela_dfa dfa_contem_aba ++
  [teste_cadeia dfa_contem_aba [1;0;1;0;1];
   teste_cadeia dfa_contem_aba [0;0;1;1];
   "";
   "Linguagem vazia? dfa_vazio: " ++ bool_str (linguagem_vazia dfa_vazio)
     ++ "   universal? dfa_universal: "
     ++ bool_str (linguagem_universal dfa_universal)
     ++ "   paridade universal? "
     ++ bool_str (linguagem_universal dfa_paridade);
   "Estados alcançáveis de termina-abb: "
     ++ conjunto_str (alcancaveis dfa_termina_abb);
   "Pares de estados distinguíveis em termina-abb: "
     ++ nat_str (List.length
          (filter (fun t => match snd t with
                            | Some _ => true | None => false end)
                  (pares_distinguiveis dfa_termina_abb)))
     ++ " de 6 (Myhill–Nerode: nenhum par se funde, 4 é o mínimo)"]).

Definition texto_nfa : string := linhas (
  ["NFA — adivinhar também é computar";
   "";
   "Termina com abb, adivinhando onde o abb final começa:";
   "  q0 --a--> {q0,q1}  --b--> {q0};  q1 --b--> {q2};  q2 --b--> {q3*}";
   "  abb    " ++ veredito (aceita_nfa nfa_termina_abb [0;1;1])
     ++ "   conjuntos "
     ++ trajeto_nfa_str (trajeto_nfa nfa_termina_abb [0] [0;1;1]);
   "  aba    " ++ veredito (aceita_nfa nfa_termina_abb [0;1;0])
     ++ "   conjuntos "
     ++ trajeto_nfa_str (trajeto_nfa nfa_termina_abb [0] [0;1;0]);
   "";
   "Contém aba (NFA):";
   "  baba   " ++ veredito (aceita_nfa nfa_contem_aba [1;0;1;0])
     ++ "   conjuntos "
     ++ trajeto_nfa_str (trajeto_nfa nfa_contem_aba [0] [1;0;1;0]);
   "";
   "Com épsilon: a* ∪ b* (q0 -ε-> q1 laço dos a's, q0 -ε-> q2 laço dos b's)";
   "  fecho épsilon de {q0} = "
     ++ conjunto_str (conjunto_inicial nfa_a_estrela_ou_b_estrela);
   "  aaa    " ++ veredito (aceita_nfa nfa_a_estrela_ou_b_estrela [0;0;0]);
   "  bb     " ++ veredito (aceita_nfa nfa_a_estrela_ou_b_estrela [1;1]);
   "  ab     " ++ veredito (aceita_nfa nfa_a_estrela_ou_b_estrela [0;1])
     ++ "  (misturou, saiu da linguagem)"]).

Definition linha_conjunto (a : NFA) (conjuntos : list (list nat))
    (i : nat) : string :=
  let s := nth i conjuntos [] in
  "  q" ++ nat_str i ++ " = " ++ conjunto_str s
  ++ (if existsb (nfa_final a) s then "* " else "  ")
  ++ "--a--> q" ++ nat_str (indice_de (passo_conjunto a s 0) conjuntos)
  ++ "   --b--> q" ++ nat_str (indice_de (passo_conjunto a s 1) conjuntos).

Definition texto_subconjuntos : string :=
  let cs_abb := subconjuntos nfa_termina_abb in
  let cs_aba := subconjuntos nfa_contem_aba in
  linhas (
  ["Construção dos subconjuntos — NFA vira DFA, conjunto a conjunto";
   "";
   "Termina com abb: " ++ nat_str (List.length cs_abb)
     ++ " conjuntos alcançáveis (de 2^4 = 16 possíveis)"]
  ++ map (linha_conjunto nfa_termina_abb cs_abb)
         (seq_ate (List.length cs_abb)) ++
  ["  confere com o NFA em todas as cadeias de comprimento ≤ 9: "
     ++ bool_str (conversao_confere nfa_termina_abb 9);
   "";
   "Contém aba: " ++ nat_str (List.length cs_aba)
     ++ " conjuntos alcançáveis"]
  ++ map (linha_conjunto nfa_contem_aba cs_aba)
         (seq_ate (List.length cs_aba)) ++
  ["  confere com o NFA em todas as cadeias de comprimento ≤ 9: "
     ++ bool_str (conversao_confere nfa_contem_aba 9);
   "  com épsilon (a* ∪ b*): "
     ++ nat_str (List.length (subconjuntos nfa_a_estrela_ou_b_estrela))
     ++ " conjuntos, confere até comprimento 8: "
     ++ bool_str (conversao_confere nfa_a_estrela_ou_b_estrela 8);
   "";
   "O DFA resultante é determinístico por construção: cada conjunto";
   "tem exatamente um sucessor por símbolo."]).

Definition texto_minimizacao : string := linhas (
  ["Minimização de Moore — fundir o que nenhuma cadeia distingue";
   "";
   "Paridade com fase módulo 3: 6 estados, classes "
     ++ lista_nat_str (classes_moore dfa_redundante)
     ++ " → " ++ nat_str (n_classes dfa_redundante) ++ " estados"]
  ++ tabela_dfa (dfa_minimizado dfa_redundante) ++
  ["  confere com o original em todas as cadeias de comprimento ≤ 9: "
     ++ bool_str (minimizacao_confere dfa_redundante 9);
   "";
   "Termina com abb: " ++ nat_str (dfa_n dfa_termina_abb)
     ++ " estados → " ++ nat_str (n_classes dfa_termina_abb)
     ++ " (já era mínimo; os 6 pares são distinguíveis)";
   "Contém aba via subconjuntos: "
     ++ nat_str (dfa_n (dfa_subconjuntos nfa_contem_aba))
     ++ " estados → "
     ++ nat_str (n_classes (dfa_subconjuntos nfa_contem_aba))
     ++ " após Moore, confere até comprimento 8: "
     ++ bool_str (minimizacao_confere (dfa_subconjuntos nfa_contem_aba) 8);
   "União paridade ∪ termina-abb: "
     ++ nat_str (dfa_n (uniao dfa_paridade dfa_termina_abb))
     ++ " estados do produto → "
     ++ nat_str (n_classes (uniao dfa_paridade dfa_termina_abb))
     ++ " minimizados"]).

Definition texto_equivalencia : string := linhas (
  ["Equivalência — busca em largura no produto dos dois DFAs";
   "";
   "termina-abb × termina-bab: equivalentes? "
     ++ bool_str (equivalentes dfa_termina_abb dfa_termina_bab)
     ++ ", menor testemunha que os separa: "
     ++ opcao_cadeia_str (testemunha_distincao dfa_termina_abb
                                                dfa_termina_bab);
   "redundante (6 estados) × paridade (2): equivalentes? "
     ++ bool_str (equivalentes dfa_redundante dfa_paridade);
   "contém-aba (DFA direto) × contém-aba (NFA→subconjuntos→Moore): "
     ++ bool_str (equivalentes dfa_contem_aba
                    (dfa_minimizado (dfa_subconjuntos nfa_contem_aba)));
   "termina-abb × contém-abb: equivalentes? "
     ++ bool_str (equivalentes dfa_termina_abb dfa_contem_abb)
     ++ ", testemunha: "
     ++ opcao_cadeia_str (testemunha_distincao dfa_termina_abb
                                                dfa_contem_abb);
   "";
   "Sem testemunha no produto finito, as linguagens são iguais:";
   "a busca visita cada par de estados no máximo uma vez."]).

Definition texto_fechos : string := linhas (
  ["Fechos das linguagens regulares — provados em Coq";
   "";
   "Complemento: troca finais e não-finais.";
   "  paridade recusa a; complemento aceita a: "
     ++ veredito (aceita (complemento dfa_paridade) [0]);
   "  teorema: aceita (complemento d) w = negb (aceita d w), para todo d, w";
   "";
   "União e interseção: produto de estados (q1, q2).";
   "  paridade ∪ termina-abb: "
     ++ nat_str (dfa_n (uniao dfa_paridade dfa_termina_abb))
     ++ " estados; abb " ++ veredito (aceita (uniao dfa_paridade
                                              dfa_termina_abb) [0;1;1])
     ++ " (pelo termina-abb)";
   "  paridade ∩ termina-abb: aabb "
     ++ veredito (aceita (intersecao dfa_paridade dfa_termina_abb)
                         [0;0;1;1])
     ++ ", abb " ++ veredito (aceita (intersecao dfa_paridade
                                       dfa_termina_abb) [0;1;1])
     ++ " (abb tem um a só: paridade ímpar)";
   "  teoremas: aceita_uniao e aceita_intersecao, via corre_produto"]).

Definition texto_regex : string :=
  let derivs := estados_derivadas re_termina_abb in
  linhas (
  ["Expressões regulares e derivadas de Brzozowski";
   "";
   "r = " ++ regex_str re_termina_abb ++ "   (termina com abb)";
   "  derivada por a: " ++ regex_str (derivada 0 re_termina_abb);
   "  derivada por b: " ++ regex_str (derivada 1 re_termina_abb);
   "  babb " ++ veredito (aceita_regex re_termina_abb [1;0;1;1])
     ++ ", aba " ++ veredito (aceita_regex re_termina_abb [0;1;0]);
   "  estados do DFA das derivadas: " ++ nat_str (List.length derivs)
     ++ " (os mesmos 4 do DFA feito à mão)";
   "  confere com o DFA termina-abb até comprimento 9: "
     ++ bool_str (regex_confere_dfa re_termina_abb dfa_termina_abb 9);
   "";
   "(ab)* : " ++ nat_str (List.length (estados_derivadas re_ab_estrela))
     ++ " estados de derivadas (inclui ∅, o beco sem saída);";
   "  abab " ++ veredito (aceita_regex re_ab_estrela [0;1;0;1])
     ++ ", aba " ++ veredito (aceita_regex re_ab_estrela [0;1;0]);
   "a*b* : aabbb " ++ veredito (aceita_regex re_a_estrela_b_estrela
                                              [0;0;1;1;1])
     ++ ", ba " ++ veredito (aceita_regex re_a_estrela_b_estrela [1;0]);
   "";
   "teorema: aceita_regex (derivada a r) w = aceita_regex r (a :: w)"]).

Definition texto_bombeamento : string := linhas (
  ["Lema do bombeamento — por que a^n b^n não é regular";
   "";
   "Se fosse regular com comprimento de bombeamento p, a cadeia";
   "s = a^p b^p teria uma divisão s = xyz, |xy| ≤ p, |y| ≥ 1, com";
   "x y^k z na linguagem para todo k. Mas y só tem a's, e bombear";
   "desequilibra a contagem. Verificação exaustiva das divisões:";
   ""]
  ++ map (fun p =>
            "  p = " ++ nat_str p ++ ": s = "
            ++ cadeia_curta (repeat 0 p ++ repeat 1 p)
            ++ ", " ++ nat_str (List.length (divisoes p))
            ++ " divisões, todas quebram ao bombear 0, 2 e 3 vezes: "
            ++ bool_str (bombeamento_confere p))
         [1;2;3;4;5;6] ++
  ["";
   "É a sombra finita da prova geral (p até 6), e dizemos isso sem";
   "disfarce: o argumento para p arbitrário é o do parágrafo acima."]).

Definition nome_nao_terminal_anbn (q : nat) : string :=
  match q with
  | 0 => "S" | 1 => "A" | 2 => "B" | 3 => "X" | _ => "?"
  end.

Definition celula_str (nomes : nat -> string) (c : list nat) : string :=
  match c with
  | [] => "·"
  | _ => String.concat "" (map nomes c)
  end.

Definition tabela_cyk_str (nomes : nat -> string) (g : Gramatica)
    (w : list nat) : list string :=
  map (fun linha =>
         "  " ++ String.concat "  " (map (celula_str nomes) linha))
      (cyk_tabela g w).

Definition texto_cyk : string := linhas (
  ["Gramáticas livres de contexto e o algoritmo CYK";
   "";
   "a^n b^n (n ≥ 1) em forma normal de Chomsky:";
   "  S → A X | A B    X → S B    A → a    B → b";
   "  aabb " ++ veredito (cyk_aceita gram_anbn [0;0;1;1])
     ++ "   tabela CYK (linha = comprimento da subcadeia):"]
  ++ tabela_cyk_str nome_nao_terminal_anbn gram_anbn [0;0;1;1] ++
  ["  aaabbb " ++ veredito (cyk_aceita gram_anbn [0;0;0;1;1;1])
     ++ ", aaabb " ++ veredito (cyk_aceita gram_anbn [0;0;0;1;1])
     ++ ", abab " ++ veredito (cyk_aceita gram_anbn [0;1;0;1]);
   "";
   "Parênteses balanceados: S → S S | L X | L R, X → S R, L → (, R → )";
   "  (()) " ++ veredito (cyk_aceita gram_parenteses [0;0;1;1])
     ++ ", ()(()) " ++ veredito (cyk_aceita gram_parenteses [0;1;0;0;1;1])
     ++ ", (() " ++ veredito (cyk_aceita gram_parenteses [0;0;1]);
   "";
   "O que o autômato finito não conta, a gramática conta: a^n b^n";
   "é livre de contexto, mas não regular (ver bombeamento)."]).

Definition texto_contagem : string := linhas (
  ["Contagem — quantas cadeias de cada comprimento são aceitas";
   "";
   "comprimento n:        "
     ++ String.concat "  " (map nat_str [0;1;2;3;4;5;6;7;8;9;10]);
   "termina com abb:      "
     ++ String.concat "  " (map (fun n => nat_str
                                   (conta_aceitas dfa_termina_abb n))
                                [0;1;2;3;4;5;6;7;8;9;10]);
   "paridade de a's:      "
     ++ String.concat "  " (map (fun n => nat_str
                                   (conta_aceitas dfa_paridade n))
                                [0;1;2;3;4;5;6;7;8;9;10]);
   "";
   "Termina-abb dobra a cada símbolo extra: fixado o sufixo abb,";
   "os n-3 primeiros símbolos são livres — 2^(n-3) cadeias.";
   "Paridade aceita metade de tudo: 2^(n-1) para n ≥ 1.";
   "Contagem por enumeração e por programação dinâmica concordam";
   "até n = 10: "
     ++ bool_str (forallb (fun n => Nat.eqb
                              (conta_dp dfa_termina_abb n)
                              (conta_aceitas dfa_termina_abb n))
                          [0;1;2;3;4;5;6;7;8;9;10]);
   "Aceitas de comprimento ≤ 6 em termina-abb: "
     ++ nat_str (conta_aceitas_ate dfa_termina_abb 6)
     ++ " (1+2+4+8, os comprimentos 3 a 6)"]).

Definition texto_provas : string := linhas (
  ["Provas em Coq — conferidas a cada compilação";
   "";
   "Gerais (para todo autômato e toda cadeia):";
   "  corre_app              correr w1++w2 = correr w1, depois w2";
   "  determinismo           a transição é função: trajeto único";
   "  trajeto_comprimento    o trajeto tem |w|+1 estados";
   "  aceita_complemento     complemento aceita o que o original recusa";
   "  complemento_involutivo complementar duas vezes volta ao original";
   "  corre_produto          o produto simula os dois DFAs em paralelo";
   "  aceita_uniao           união por produto aceita a união";
   "  aceita_intersecao      idem, interseção";
   "  paridade_correta       paridade aceita sse o número de a's é par";
   "  derivada_aceita        a derivada de Brzozowski desloca a cadeia";
   "  fecho_eps_contem       o fecho épsilon contém o conjunto original";
   "  todas_cadeias_comprimento  há 2^n cadeias de comprimento n";
   "";
   "Finitas exaustivas (Example por reflexividade): conversão por";
   "subconjuntos e minimização conferem até comprimento 8–9, CYK";
   "nos exemplos, bombeamento para p = 1..6. Print Assumptions no";
   "fim de Automatos.v: nenhum axioma além da biblioteca padrão."]).

Definition texto_demo : string := linhas (
  ["ARA 376 — Linguagens formais e autômatos em Coq";
   "A fita passa, o estado fica";
   "";
   "DFA termina com abb (4 estados): babb "
     ++ veredito (aceita dfa_termina_abb [1;0;1;1])
     ++ ", trajeto " ++ trajeto_str (trajeto dfa_termina_abb 0 [1;0;1;1]);
   "DFA paridade de a's: aba " ++ veredito (aceita dfa_paridade [0;1;0])
     ++ " (provado: aceita sse #a é par)";
   "NFA termina com abb adivinha o começo: abb "
     ++ veredito (aceita_nfa nfa_termina_abb [0;1;1])
     ++ ", conjuntos "
     ++ trajeto_nfa_str (trajeto_nfa nfa_termina_abb [0] [0;1;1]);
   "Subconjuntos: contém-aba tem "
     ++ nat_str (List.length (subconjuntos nfa_contem_aba))
     ++ " conjuntos alcançáveis, Moore funde para "
     ++ nat_str (n_classes (dfa_subconjuntos nfa_contem_aba)) ++ " estados";
   "Minimização: paridade com fase (6 estados) vira "
     ++ nat_str (n_classes dfa_redundante) ++ " estados";
   "Equivalência: termina-abb × termina-bab separados por "
     ++ opcao_cadeia_str (testemunha_distincao dfa_termina_abb
                                                dfa_termina_bab);
   "Regex (a|b)*abb: derivadas fecham em "
     ++ nat_str (List.length (estados_derivadas re_termina_abb))
     ++ " estados, como o DFA";
   "Bombeamento: a^p b^p quebra em todas as divisões, p = 1..6 ("
     ++ nat_str (List.length (divisoes 6)) ++ " divisões só para p = 6)";
   "CYK: aaabbb " ++ veredito (cyk_aceita gram_anbn [0;0;0;1;1;1])
     ++ ", (()) " ++ veredito (cyk_aceita gram_parenteses [0;0;1;1]);
   "Contagem termina-abb n=3..8: "
     ++ String.concat ", " (map (fun n => nat_str
                                   (conta_aceitas dfa_termina_abb n))
                                [3;4;5;6;7;8])
     ++ " (dobra: sufixo fixo, prefixo livre)";
   "Fechos provados: complemento, união e interseção por produto";
   "";
   "STOP. A fita acabou, o estado ficou. STOP"]).

Definition texto_ajuda : string := linhas (
  ["ARA 376 — Linguagens formais e autômatos em Coq";
   "A fita passa, o estado fica";
   "";
   "uso: ./bin/ara376 <comando>";
   "";
   "  demo            passeio determinístico pelo assunto";
   "  dfa             simulação, trajetos, vazia/universal, Myhill–Nerode";
   "  nfa             adivinhação e fecho épsilon";
   "  subconjuntos    conversão NFA → DFA conjunto a conjunto";
   "  minimizacao     refinamento de Moore";
   "  equivalencia    testemunha que separa dois DFAs";
   "  fechos          complemento, união e interseção (provados)";
   "  regex           expressões regulares e derivadas de Brzozowski";
   "  bombeamento     por que a^n b^n não é regular";
   "  cyk             gramáticas livres de contexto e CYK";
   "  contagem        cadeias aceitas por comprimento";
   "  provas          o que está provado em Coq, e como";
   "  grafico         SVG da contagem (assets/grafico.svg)";
   "  pagina          HTML da página-telegrama";
   "  api <nome> [x]  JSON: resumo, dfa, nfa, minimizacao, regex,";
   "                  bombeamento, cyk";
   "  --version       ARA 376 1.0.0";
   "";
   "web: make serve  →  http://127.0.0.1:3760/ (só localhost)"]).

(* ----------------------------------------------------------------- *)
(* Gráfico SVG: contagem de cadeias aceitas por comprimento           *)
(* ----------------------------------------------------------------- *)

Definition barra_svg (i n : nat) : string :=
  let v := conta_aceitas dfa_termina_abb n in
  let h := (n - 2) * 26 in
  let x := 70 + i * 62 in
  let y := 300 - h in
  "<rect x='" ++ nat_str x ++ "' y='" ++ nat_str y
  ++ "' width='42' height='" ++ nat_str h
  ++ "' fill='#8a6d3b' stroke='#4a3a1a'/>"
  ++ "<text x='" ++ nat_str (x + 21) ++ "' y='" ++ nat_str (y - 8)
  ++ "' text-anchor='middle' font-family='Courier New,monospace'"
  ++ " font-size='15' fill='#33302a'>" ++ nat_str v ++ "</text>"
  ++ "<text x='" ++ nat_str (x + 21) ++ "' y='322'"
  ++ " text-anchor='middle' font-family='Courier New,monospace'"
  ++ " font-size='14' fill='#33302a'>n=" ++ nat_str n ++ "</text>".

Definition grafico_svg : string :=
  linhas (
  ["<svg xmlns='http://www.w3.org/2000/svg' width='640' height='360'"
   ++ " viewBox='0 0 640 360'>";
   "<rect width='640' height='360' fill='#f3ead8'/>";
   "<text x='320' y='36' text-anchor='middle'"
   ++ " font-family='Courier New,monospace' font-size='19'"
   ++ " fill='#33302a'>CADEIAS QUE TERMINAM COM abb</text>";
   "<text x='320' y='58' text-anchor='middle'"
   ++ " font-family='Courier New,monospace' font-size='13'"
   ++ " fill='#6b6250'>aceitas por comprimento n — dobra a cada símbolo"
   ++ " (altura em escala log2)</text>";
   "<line x1='50' y1='300' x2='600' y2='300' stroke='#4a3a1a'"
   ++ " stroke-width='2'/>"]
  ++ map (fun i => barra_svg i (i + 3)) (seq_ate 8) ++
  ["<text x='320' y='348' text-anchor='middle'"
   ++ " font-family='Courier New,monospace' font-size='12'"
   ++ " fill='#6b6250'>ARA 376 — sufixo fixo abb, prefixo livre:"
   ++ " 2^(n-3) cadeias</text>";
   "</svg>"]).

(* ----------------------------------------------------------------- *)
(* Página-telegrama (HTML)                                            *)
(* ----------------------------------------------------------------- *)

Definition pagina_html : string := linhas (
  ["<!DOCTYPE html>";
   "<html lang='pt-BR'><head><meta charset='utf-8'>";
   "<title>ARA 376 — Linguagens formais e autômatos em Coq</title>";
   "<style>";
   "body{background:#d8cdb4;margin:0;padding:28px 12px;"
   ++ "font-family:'Courier New',Courier,monospace;color:#33302a}";
   ".telegrama{max-width:760px;margin:0 auto;background:#f3ead8;"
   ++ "border:1px solid #b3a582;padding:34px 44px 40px;position:relative;"
   ++ "box-shadow:0 2px 10px rgba(60,50,30,.25)}";
   ".telegrama:before,.telegrama:after{content:'';position:absolute;"
   ++ "left:0;right:0;height:10px;"
   ++ "background:radial-gradient(circle at 8px 5px,#d8cdb4 4px,"
   ++ "transparent 4.5px);background-size:22px 10px}";
   ".telegrama:before{top:-5px}.telegrama:after{bottom:-5px}";
   "h1{font-size:24px;letter-spacing:2px;margin:6px 0 2px;"
   ++ "text-transform:uppercase}";
   "h2{font-size:16px;letter-spacing:1px;margin:26px 0 8px;"
   ++ "text-transform:uppercase;border-bottom:1px dashed #b3a582;"
   ++ "padding-bottom:4px}";
   ".slogan{font-style:italic;color:#6b6250;margin:0 0 14px}";
   ".cabecalho{border-top:3px double #8a6d3b;"
   ++ "border-bottom:3px double #8a6d3b;padding:8px 0;"
   ++ "font-size:13px;color:#6b6250}";
   "table{border-collapse:collapse;margin:8px 0}";
   "td,th{border:1px solid #c9bc97;padding:5px 12px;text-align:left;"
   ++ "font-size:14px}";
   "th{background:#eadfc4}";
   ".carimbo{position:absolute;top:96px;right:36px;"
   ++ "border:3px double #7a3b2e;color:#7a3b2e;padding:4px 14px;"
   ++ "transform:rotate(-6deg);font-weight:bold;letter-spacing:3px;"
   ++ "opacity:.85}";
   "a{color:#7a3b2e}";
   "code{background:#eadfc4;padding:1px 5px}";
   "</style></head><body>";
   "<div class='telegrama'>";
   "<div class='cabecalho'>TELEGRAMA Nº 376 · VIA COQ · "
   ++ "ALFABETO {a, b} · PARE</div>";
   "<h1>Linguagens formais e autômatos</h1>";
   "<p class='slogan'>A fita passa, o estado fica</p>";
   "<div class='carimbo'>PROVADO</div>";
   "<p>DESTINATÁRIO: quem lê. TEXTO: autômatos finitos, expressões";
   "regulares, gramáticas livres de contexto — calculados e provados";
   "em Coq, extraídos para OCaml. PARE</p>";
   "<h2>Valores da fita</h2>";
   "<table><tr><th>Pergunta</th><th>Resposta</th></tr>";
   "<tr><td>Menor cadeia que termina com abb</td><td>"
   ++ opcao_cadeia_str (menor_aceita dfa_termina_abb) ++ "</td></tr>";
   "<tr><td>Conjuntos alcançáveis (contém aba)</td><td>"
   ++ nat_str (List.length (subconjuntos nfa_contem_aba))
   ++ ", Moore funde para "
   ++ nat_str (n_classes (dfa_subconjuntos nfa_contem_aba))
   ++ " estados</td></tr>";
   "<tr><td>Paridade com fase: 6 estados viram</td><td>"
   ++ nat_str (n_classes dfa_redundante) ++ "</td></tr>";
   "<tr><td>Derivadas de (a|b)*abb fecham em</td><td>"
   ++ nat_str (List.length (estados_derivadas re_termina_abb))
   ++ " estados</td></tr>";
   "<tr><td>Testemunha termina-abb × termina-bab</td><td>"
   ++ opcao_cadeia_str (testemunha_distincao dfa_termina_abb
                                              dfa_termina_bab)
   ++ "</td></tr>";
   "<tr><td>Aceitas termina-abb, n = 8</td><td>"
   ++ nat_str (conta_aceitas dfa_termina_abb 8) ++ "</td></tr>";
   "<tr><td>CYK aaabbb / (())</td><td>"
   ++ veredito (cyk_aceita gram_anbn [0;0;0;1;1;1]) ++ " / "
   ++ veredito (cyk_aceita gram_parenteses [0;0;1;1]) ++ "</td></tr>";
   "</table>";
   "<h2>API (JSON)</h2>";
   "<p><a href='/api/resumo'>/api/resumo</a> · "
   ++ "<a href='/api/dfa?nome=termina-abb'>/api/dfa?nome=termina-abb</a>"
   ++ " · <a href='/api/minimizacao'>/api/minimizacao</a> · "
   ++ "<a href='/api/regex'>/api/regex</a> · "
   ++ "<a href='/api/bombeamento'>/api/bombeamento</a> · "
   ++ "<a href='/api/cyk?cadeia=aabb'>/api/cyk?cadeia=aabb</a></p>";
   "<p>STOP. FIM DO TELEGRAMA. STOP</p>";
   "</div></body></html>"]).

(* ----------------------------------------------------------------- *)
(* API JSON                                                           *)
(* ----------------------------------------------------------------- *)

Definition json_bool (b : bool) : string := if b then "true" else "false".

Definition api_resumo : string :=
  "{""projeto"":""ARA 376"",""tema"":""linguagens formais e autômatos"","
  ++ """linguagem"":""Coq"",""slogan"":""A fita passa, o estado fica"","
  ++ """menor_termina_abb"":""" ++ opcao_cadeia_str (menor_aceita dfa_termina_abb)
  ++ """,""subconjuntos_contem_aba"":"
  ++ nat_str (List.length (subconjuntos nfa_contem_aba))
  ++ ",""minimizado_contem_aba"":"
  ++ nat_str (n_classes (dfa_subconjuntos nfa_contem_aba))
  ++ ",""derivadas_termina_abb"":"
  ++ nat_str (List.length (estados_derivadas re_termina_abb))
  ++ ",""aceitas_termina_abb_n8"":"
  ++ nat_str (conta_aceitas dfa_termina_abb 8) ++ "}"
  ++ "
".

Definition api_dfa (nome : string) : nat * string :=
  let resp := fun (d : DFA) =>
    (0, "{""nome"":""" ++ nome ++ """,""estados"":" ++ nat_str (dfa_n d)
        ++ ",""inicial"":" ++ nat_str (dfa_inicial d)
        ++ ",""finais"":[" ++ lista_nat_str (lista_finais d) ++ "]"
        ++ ",""menor_aceita"":""" ++ opcao_cadeia_str (menor_aceita d)
        ++ """,""minimizado"":" ++ nat_str (n_classes d) ++ "}"
        ++ "
") in
  if String.eqb nome "paridade" then resp dfa_paridade
  else if String.eqb nome "termina-abb" then resp dfa_termina_abb
  else if String.eqb nome "contem-aba" then resp dfa_contem_aba
  else if String.eqb nome "redundante" then resp dfa_redundante
  else (2, "{""erro"":""nome inválido; use paridade, termina-abb, "
           ++ "contem-aba ou redundante""}" ++ "
").

Definition api_nfa (nome : string) : nat * string :=
  let resp := fun (a : NFA) =>
    (0, "{""nome"":""" ++ nome ++ """,""estados"":" ++ nat_str (nfa_n a)
        ++ ",""subconjuntos"":" ++ nat_str (List.length (subconjuntos a))
        ++ ",""minimizado"":" ++ nat_str (n_classes (dfa_subconjuntos a))
        ++ ",""conversao_confere_ate_9"":"
        ++ json_bool (conversao_confere a 9) ++ "}"
        ++ "
") in
  if String.eqb nome "termina-abb" then resp nfa_termina_abb
  else if String.eqb nome "contem-aba" then resp nfa_contem_aba
  else if String.eqb nome "eps" then resp nfa_a_estrela_ou_b_estrela
  else (2, "{""erro"":""nome inválido; use termina-abb, contem-aba "
           ++ "ou eps""}" ++ "
").

Definition api_minimizacao : string :=
  "{""redundante_antes"":" ++ nat_str (dfa_n dfa_redundante)
  ++ ",""redundante_depois"":" ++ nat_str (n_classes dfa_redundante)
  ++ ",""termina_abb"":" ++ nat_str (n_classes dfa_termina_abb)
  ++ ",""subconjuntos_contem_aba_antes"":"
  ++ nat_str (dfa_n (dfa_subconjuntos nfa_contem_aba))
  ++ ",""subconjuntos_contem_aba_depois"":"
  ++ nat_str (n_classes (dfa_subconjuntos nfa_contem_aba))
  ++ ",""uniao_antes"":" ++ nat_str (dfa_n (uniao dfa_paridade
                                                  dfa_termina_abb))
  ++ ",""uniao_depois"":"
  ++ nat_str (n_classes (uniao dfa_paridade dfa_termina_abb)) ++ "}"
  ++ "
".

Definition api_regex : string :=
  "{""expressao"":""(a|b)*abb"","
  ++ """derivada_a"":""" ++ regex_str (derivada 0 re_termina_abb) ++ ""","
  ++ """estados_derivadas"":"
  ++ nat_str (List.length (estados_derivadas re_termina_abb))
  ++ ",""estados_ab_estrela"":"
  ++ nat_str (List.length (estados_derivadas re_ab_estrela))
  ++ ",""confere_dfa_ate_9"":"
  ++ json_bool (regex_confere_dfa re_termina_abb dfa_termina_abb 9)
  ++ "}" ++ "
".

Definition api_bombeamento : string :=
  "{""linguagem"":""a^n b^n"","
  ++ """divisoes"":[" 
  ++ String.concat "," (map (fun p => nat_str (List.length (divisoes p)))
                             [1;2;3;4;5;6])
  ++ "],""todas_quebram"":"
  ++ json_bool (forallb bombeamento_confere [1;2;3;4;5;6]) ++ "}"
  ++ "
".

Fixpoint parse_cadeia (s : string) : option (list nat) :=
  match s with
  | EmptyString => Some []
  | String c resto =>
      match parse_cadeia resto with
      | None => None
      | Some w =>
          if Ascii.eqb c "a"%char then Some (0 :: w)
          else if Ascii.eqb c "b"%char then Some (1 :: w)
          else None
      end
  end.

Definition api_cyk (cadeia : string) : nat * string :=
  match parse_cadeia cadeia with
  | None => (2, "{""erro"":""cadeia inválida; use só a e b""}" ++ "
")
  | Some w =>
      (0, "{""cadeia"":""" ++ cadeia ++ ""","
          ++ """anbn"":" ++ json_bool (cyk_aceita gram_anbn w)
          ++ ",""parenteses"":"
          ++ json_bool (cyk_aceita gram_parenteses w) ++ "}"
          ++ "
")
  end.

Definition api (args : list string) : nat * string :=
  match args with
  | [nome] =>
      if String.eqb nome "resumo" then (0, api_resumo)
      else if String.eqb nome "minimizacao" then (0, api_minimizacao)
      else if String.eqb nome "regex" then (0, api_regex)
      else if String.eqb nome "bombeamento" then (0, api_bombeamento)
      else (3, "{""erro"":""rota desconhecida""}" ++ "
")
  | [nome; valor] =>
      if String.eqb nome "dfa" then api_dfa valor
      else if String.eqb nome "nfa" then api_nfa valor
      else if String.eqb nome "cyk" then api_cyk valor
      else (3, "{""erro"":""rota desconhecida""}" ++ "
")
  | _ => (2, "{""erro"":""uso: api <nome> [valor]""}" ++ "
")
  end.

(* ----------------------------------------------------------------- *)
(* Despachante                                                        *)
(* ----------------------------------------------------------------- *)

Definition executar (args : list string) : nat * string :=
  match args with
  | [] => (0, texto_ajuda)
  | ["api"] => api []
  | "api" :: resto => api resto
  | [cmd] =>
      if String.eqb cmd "--version" then (0, "ARA 376 1.0.0" ++ "
")
      else if String.eqb cmd "demo" then (0, texto_demo)
      else if String.eqb cmd "dfa" then (0, texto_dfa)
      else if String.eqb cmd "nfa" then (0, texto_nfa)
      else if String.eqb cmd "subconjuntos"
        then (0, texto_subconjuntos)
      else if String.eqb cmd "minimizacao"
        then (0, texto_minimizacao)
      else if String.eqb cmd "equivalencia"
        then (0, texto_equivalencia)
      else if String.eqb cmd "fechos" then (0, texto_fechos)
      else if String.eqb cmd "regex" then (0, texto_regex)
      else if String.eqb cmd "bombeamento"
        then (0, texto_bombeamento)
      else if String.eqb cmd "cyk" then (0, texto_cyk)
      else if String.eqb cmd "contagem" then (0, texto_contagem)
      else if String.eqb cmd "provas" then (0, texto_provas)
      else if String.eqb cmd "grafico" then (0, grafico_svg)
      else if String.eqb cmd "pagina" then (0, pagina_html)
      else if String.eqb cmd "ajuda" then (0, texto_ajuda)
      else if String.eqb cmd "--help" then (0, texto_ajuda)
      else (2, "comando desconhecido: " ++ cmd ++ "
" ++ texto_ajuda)
  | _ => (2, "uso: ./bin/ara376 <comando> (veja: ajuda)" ++ "
")
  end.

Extraction Language OCaml.
Require Import ExtrOcamlBasic.
Extraction "build/nucleo.ml" executar.
