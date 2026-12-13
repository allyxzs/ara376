(* ================================================================= *)
(* ARA 376 — Linguagens formais e autômatos em Coq                    *)
(* "A fita passa, o estado fica"                                      *)
(*                                                                    *)
(* Núcleo computacional e provas. O alfabeto de trabalho é {a, b},     *)
(* codificado como {0, 1}; cadeias são listas de naturais. Um DFA é   *)
(* um registro com transição como função (a tabela é só uma maneira   *)
(* de escrever a função), o que torna as provas de fecho —            *)
(* complemento, união e interseção por produto — diretas.             *)
(*                                                                    *)
(* O que está provado de forma geral (para todo autômato/cadeia):     *)
(*   - corre_app: correr w1 ++ w2 é correr w1 e depois w2;            *)
(*   - aceita_complemento / complemento_involutivo;                   *)
(*   - corre_produto, aceita_uniao, aceita_intersecao;                *)
(*   - paridade_correta: o DFA de paridade aceita sse o número de     *)
(*     a's é par (indução sobre a cadeia, generalizando o estado);    *)
(*   - deriv_aceita: a derivada de Brzozowski desloca a cadeia;       *)
(*   - fecho_eps_contem: o fecho épsilon contém o conjunto original;  *)
(*   - todas_cadeias_comprimento: há 2^n cadeias de comprimento n;    *)
(*   - trajeto_comprimento: o trajeto tem |w| + 1 estados.            *)
(* O restante (conversão por subconjuntos, minimização de Moore,      *)
(* CYK, bombeamento) é verificado exaustivamente nos casos finitos    *)
(* indicados, com Example conferidos por reflexividade a cada         *)
(* compilação. Nenhuma prova usa axiomas além dos da biblioteca       *)
(* padrão (Print Assumptions no fim do arquivo o confirma).           *)
(* ================================================================= *)

Require Import List Arith Lia Bool String.
Import ListNotations.
Open Scope nat_scope.
Close Scope string_scope.

(* ----------------------------------------------------------------- *)
(* Utilidades de conjuntos finitos de naturais (listas ordenadas)    *)
(* ----------------------------------------------------------------- *)

Fixpoint mem_nat (x : nat) (l : list nat) : bool :=
  match l with
  | [] => false
  | y :: r => Nat.eqb x y || mem_nat x r
  end.

Lemma mem_nat_In : forall x l, mem_nat x l = true <-> In x l.
Proof.
  intros x l. revert x. induction l as [|y r IH]; simpl; intro x.
  - split; [discriminate | contradiction].
  - rewrite orb_true_iff, Nat.eqb_eq, IH. split.
    + intros [H|H]; [left; symmetry; exact H | right; exact H].
    + intros [H|H]; [left; symmetry; exact H | right; exact H].
Qed.

Fixpoint insere_ordenado (x : nat) (l : list nat) : list nat :=
  match l with
  | [] => [x]
  | y :: r => if Nat.leb x y then
                if Nat.eqb x y then l else x :: l
              else y :: insere_ordenado x r
  end.

Definition canonico (l : list nat) : list nat :=
  fold_right insere_ordenado [] l.

Definition uniao_conj (a b : list nat) : list nat := canonico (a ++ b).

Fixpoint eqb_lista (a b : list nat) : bool :=
  match a, b with
  | [], [] => true
  | x :: r, y :: s => Nat.eqb x y && eqb_lista r s
  | _, _ => false
  end.

Lemma eqb_lista_eq : forall a b, eqb_lista a b = true <-> a = b.
Proof.
  induction a as [|x r IH]; destruct b as [|y s]; simpl.
  - split; reflexivity.
  - split; discriminate.
  - split; discriminate.
  - rewrite andb_true_iff, Nat.eqb_eq, IH. split.
    + intros [-> ->]. reflexivity.
    + intro H. injection H. auto.
Qed.

Fixpoint mem_lista (x : list nat) (l : list (list nat)) : bool :=
  match l with
  | [] => false
  | y :: r => eqb_lista x y || mem_lista x r
  end.

Fixpoint indice_de (x : list nat) (l : list (list nat)) : nat :=
  match l with
  | [] => 0
  | y :: r => if eqb_lista x y then 0 else S (indice_de x r)
  end.

Lemma nth_indice_de : forall l x d,
  In x l -> nth (indice_de x l) l d = x.
Proof.
  induction l as [|y r IH]; intros x d H; simpl in *.
  - contradiction.
  - destruct (eqb_lista x y) eqn:E.
    + apply eqb_lista_eq in E. symmetry. exact E.
    + apply IH. destruct H as [->|H].
      * exfalso. assert (Hv : eqb_lista x x = true).
        { apply eqb_lista_eq. reflexivity. }
        rewrite Hv in E. discriminate.
      * exact H.
Qed.

Definition seq_ate (n : nat) : list nat := seq 0 n.

(* ----------------------------------------------------------------- *)
(* DFA                                                                *)
(* ----------------------------------------------------------------- *)

Record DFA := {
  dfa_n : nat;
  dfa_inicial : nat;
  dfa_final : nat -> bool;
  dfa_trans : nat -> nat -> nat
}.

Definition passo (d : DFA) (q s : nat) : nat := dfa_trans d q s.

Fixpoint corre (d : DFA) (q : nat) (w : list nat) : nat :=
  match w with
  | [] => q
  | s :: r => corre d (passo d q s) r
  end.

Definition aceita (d : DFA) (w : list nat) : bool :=
  dfa_final d (corre d (dfa_inicial d) w).

Fixpoint trajeto (d : DFA) (q : nat) (w : list nat) : list nat :=
  match w with
  | [] => [q]
  | s :: r => q :: trajeto d (passo d q s) r
  end.

Theorem trajeto_comprimento : forall d q w,
  List.length (trajeto d q w) = S (List.length w).
Proof.
  intros d q w. revert q. induction w as [|s r IH]; intro q; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

(* Determinismo: a transição é função, logo o trajeto é único. *)
Theorem determinismo : forall d q w q1 q2,
  corre d q w = q1 -> corre d q w = q2 -> q1 = q2.
Proof. intros d q w q1 q2 H1 H2. rewrite <- H1, <- H2. reflexivity. Qed.

Theorem corre_app : forall d q w1 w2,
  corre d q (w1 ++ w2) = corre d (corre d q w1) w2.
Proof.
  intros d q w1. revert q. induction w1 as [|s r IH]; intros q w2; simpl.
  - reflexivity.
  - apply IH.
Qed.

(* A corrida só depende da função de transição. *)
Lemma corre_ext : forall d1 d2 q w,
  (forall q s, passo d1 q s = passo d2 q s) ->
  corre d1 q w = corre d2 q w.
Proof.
  intros d1 d2 q w H. revert q.
  induction w as [|s r IH]; intro q; simpl.
  - reflexivity.
  - rewrite H. apply IH.
Qed.

(* DFA a partir de tabela: trans[q][s], finais como lista. *)
Definition dfa_de_tabela (n inicial : nat) (finais : list nat)
    (tabela : list (list nat)) : DFA :=
  {| dfa_n := n;
     dfa_inicial := inicial;
     dfa_final := fun q => mem_nat q finais;
     dfa_trans := fun q s => nth s (nth q tabela []) q |}.

Definition lista_finais (d : DFA) : list nat :=
  filter (dfa_final d) (seq_ate (dfa_n d)).

(* Exemplos clássicos sobre {a=0, b=1}. *)

(* Paridade do número de a's: 2 estados, final = {0}. *)
Definition dfa_paridade : DFA :=
  dfa_de_tabela 2 0 [0] [[1;0];[0;1]].

(* Termina com abb: estado = maior prefixo de "abb" que é sufixo. *)
Definition dfa_termina_abb : DFA :=
  dfa_de_tabela 4 0 [3] [[1;0];[1;2];[1;3];[1;0]].

(* Termina com bab. *)
Definition dfa_termina_bab : DFA :=
  dfa_de_tabela 4 0 [3] [[0;1];[2;1];[0;3];[2;1]].

(* Contém aba como subcadeia. *)
Definition dfa_contem_aba : DFA :=
  dfa_de_tabela 4 0 [3] [[1;0];[1;2];[3;0];[3;3]].

(* Contém abb como subcadeia. *)
Definition dfa_contem_abb : DFA :=
  dfa_de_tabela 4 0 [3] [[1;0];[1;2];[1;3];[3;3]].

(* Paridade com estados duplicados por uma fase módulo 3: 6 estados
   para uma linguagem de 2 — matéria-prima da minimização. *)
Definition dfa_redundante : DFA :=
  dfa_de_tabela 6 0 [0;1;2]
    [[4;1];[5;2];[3;0];[1;4];[2;5];[0;3]].

(* Nenhum estado final alcançável: linguagem vazia. *)
Definition dfa_vazio : DFA :=
  dfa_de_tabela 2 0 [] [[1;0];[1;1]].

(* Tudo aceito: linguagem universal sobre {a,b}*. *)
Definition dfa_universal : DFA :=
  dfa_de_tabela 1 0 [0] [[0;0]].

(* ----------------------------------------------------------------- *)
(* Fechos: complemento, união e interseção por produto               *)
(* ----------------------------------------------------------------- *)

Definition complemento (d : DFA) : DFA :=
  {| dfa_n := dfa_n d;
     dfa_inicial := dfa_inicial d;
     dfa_final := fun q => negb (dfa_final d q);
     dfa_trans := dfa_trans d |}.

Theorem aceita_complemento : forall d w,
  aceita (complemento d) w = negb (aceita d w).
Proof.
  intros d w. unfold aceita, complemento. simpl.
  rewrite (corre_ext {| dfa_n := dfa_n d; dfa_inicial := dfa_inicial d;
                        dfa_final := fun q => negb (dfa_final d q);
                        dfa_trans := dfa_trans d |} d).
  - reflexivity.
  - intros q s. reflexivity.
Qed.

Theorem complemento_involutivo : forall d w,
  aceita (complemento (complemento d)) w = aceita d w.
Proof.
  intros d w. rewrite aceita_complemento, aceita_complemento.
  apply negb_involutive.
Qed.

(* Produto: estado (q1, q2) codificado como q1 * n2 + q2. *)
Definition codifica (n2 q1 q2 : nat) : nat := q1 * n2 + q2.

Definition produto (d1 d2 : DFA) (cond : bool -> bool -> bool) : DFA :=
  {| dfa_n := dfa_n d1 * dfa_n d2;
     dfa_inicial := codifica (dfa_n d2) (dfa_inicial d1) (dfa_inicial d2);
     dfa_final := fun q => cond (dfa_final d1 (q / dfa_n d2))
                                (dfa_final d2 (q mod dfa_n d2));
     dfa_trans := fun q s =>
       codifica (dfa_n d2)
         (passo d1 (q / dfa_n d2) s)
         (passo d2 (q mod dfa_n d2) s) |}.

Definition uniao (d1 d2 : DFA) : DFA := produto d1 d2 orb.
Definition intersecao (d1 d2 : DFA) : DFA := produto d1 d2 andb.

Lemma codifica_div : forall n2 q1 q2,
  n2 <> 0 -> q2 < n2 -> codifica n2 q1 q2 / n2 = q1.
Proof.
  intros n2 q1 q2 Hn Hq. unfold codifica.
  replace (q1 * n2 + q2) with (q2 + q1 * n2) by lia.
  rewrite Nat.div_add by exact Hn.
  rewrite Nat.div_small by exact Hq. lia.
Qed.

Lemma codifica_mod : forall n2 q1 q2,
  n2 <> 0 -> q2 < n2 -> codifica n2 q1 q2 mod n2 = q2.
Proof.
  intros n2 q1 q2 Hn Hq. unfold codifica.
  replace (q1 * n2 + q2) with (q2 + q1 * n2) by lia.
  rewrite Nat.Div0.mod_add by exact Hn.
  apply Nat.mod_small. exact Hq.
Qed.

(* Correção da simulação do produto, para todo par de estados
   dentro dos limites. *)
Theorem corre_produto : forall d1 d2 cond q1 q2 w,
  dfa_n d2 <> 0 -> q2 < dfa_n d2 ->
  (forall q s, q < dfa_n d2 -> passo d2 q s < dfa_n d2) ->
  corre (produto d1 d2 cond) (codifica (dfa_n d2) q1 q2) w
  = codifica (dfa_n d2) (corre d1 q1 w) (corre d2 q2 w).
Proof.
  intros d1 d2 cond q1 q2 w Hn Hq Hfecho.
  revert q1 q2 Hq. induction w as [|s r IH]; intros q1 q2 Hq; simpl.
  - reflexivity.
  - unfold passo, produto at 1. simpl.
    rewrite codifica_div by assumption.
    rewrite codifica_mod by assumption.
    apply IH. apply Hfecho. exact Hq.
Qed.

(* Hipótese de boa formação usada nos fechos: a transição não sai
   do conjunto de estados. Nos exemplos ela vale por computação. *)
Definition bem_formado (d : DFA) : Prop :=
  dfa_n d <> 0 /\ dfa_inicial d < dfa_n d /\
  (forall q s, q < dfa_n d -> passo d q s < dfa_n d).

Lemma corre_limite : forall d q w,
  (forall q s, q < dfa_n d -> passo d q s < dfa_n d) ->
  q < dfa_n d -> corre d q w < dfa_n d.
Proof.
  intros d q w Hf. revert q. induction w as [|s r IH]; intros q Hq; simpl.
  - exact Hq.
  - apply IH. apply Hf. exact Hq.
Qed.

Theorem aceita_produto : forall d1 d2 cond w,
  bem_formado d1 -> bem_formado d2 ->
  aceita (produto d1 d2 cond) w = cond (aceita d1 w) (aceita d2 w).
Proof.
  intros d1 d2 cond w [Hn1 [Hi1 Hf1]] [Hn2 [Hi2 Hf2]].
  unfold aceita, produto at 1. simpl.
  rewrite corre_produto by assumption.
  rewrite codifica_div by (try assumption; apply corre_limite; assumption).
  rewrite codifica_mod by (try assumption; apply corre_limite; assumption).
  reflexivity.
Qed.

Theorem aceita_uniao : forall d1 d2 w,
  bem_formado d1 -> bem_formado d2 ->
  aceita (uniao d1 d2) w = (aceita d1 w || aceita d2 w).
Proof. intros. unfold uniao. apply aceita_produto; assumption. Qed.

Theorem aceita_intersecao : forall d1 d2 w,
  bem_formado d1 -> bem_formado d2 ->
  aceita (intersecao d1 d2) w = (aceita d1 w && aceita d2 w).
Proof. intros. unfold intersecao. apply aceita_produto; assumption. Qed.

(* Os exemplos são bem formados (verificação finita dos limites:
   basta conferir os estados 0..n-1 e os símbolos 0,1). *)
Definition bem_formado_bool (d : DFA) : bool :=
  (0 <? dfa_n d) && (dfa_inicial d <? dfa_n d) &&
  forallb (fun q => forallb (fun s => passo d q s <? dfa_n d) [0;1])
          (seq_ate (dfa_n d)).

Example bf_paridade : bem_formado_bool dfa_paridade = true.
Proof. reflexivity. Qed.
Example bf_termina_abb : bem_formado_bool dfa_termina_abb = true.
Proof. reflexivity. Qed.
Example bf_contem_aba : bem_formado_bool dfa_contem_aba = true.
Proof. reflexivity. Qed.
Example bf_redundante : bem_formado_bool dfa_redundante = true.
Proof. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(* Correção do DFA de paridade (prova geral por indução)              *)
(* ----------------------------------------------------------------- *)

Fixpoint conta_a (w : list nat) : nat :=
  match w with
  | [] => 0
  | s :: r => (if Nat.eqb s 0 then 1 else 0) + conta_a r
  end.

Lemma nth_nil_lista : forall (n : nat) (d : nat), nth n [] d = d.
Proof. destruct n; intro d; reflexivity. Qed.

Lemma paridade_corre : forall w q,
  q <= 1 ->
  corre dfa_paridade q w =
    if Nat.even (conta_a w) then q else 1 - q.
Proof.
  induction w as [|s r IH]; intros q Hq.
  - reflexivity.
  - destruct s as [|[|s']].
    + (* s = a: troca de estado; a paridade de a's inverte *)
      assert (Hev : Nat.even (conta_a (0 :: r))
                    = negb (Nat.even (conta_a r))).
      { change (conta_a (0 :: r)) with (S (conta_a r)).
        rewrite Nat.even_succ. symmetry. apply Nat.negb_even. }
      rewrite Hev.
      destruct q as [|[|q']]; try lia; simpl corre;
        rewrite IH by lia;
        destruct (Nat.even (conta_a r)); reflexivity.
    + (* s = b: estado fica; conta_a não muda *)
      change (conta_a (1 :: r)) with (conta_a r).
      destruct q as [|[|q']]; try lia; simpl corre;
        rewrite IH by lia; reflexivity.
    + (* símbolos fora de {a,b}: a tabela devolve o próprio estado *)
      change (conta_a (S (S s') :: r)) with (conta_a r).
      assert (Hpasso : passo dfa_paridade q (S (S s')) = q).
      { destruct q as [|[|q']]; try lia;
          unfold passo, dfa_paridade, dfa_de_tabela; simpl;
          apply nth_nil_lista. }
      change (corre dfa_paridade q (S (S s') :: r))
        with (corre dfa_paridade (passo dfa_paridade q (S (S s'))) r).
      rewrite Hpasso. rewrite IH by lia. reflexivity.
Qed.

Theorem paridade_correta : forall w,
  aceita dfa_paridade w = Nat.even (conta_a w).
Proof.
  intro w. unfold aceita. simpl.
  rewrite paridade_corre by lia.
  destruct (Nat.even (conta_a w)); reflexivity.
Qed.

(* ----------------------------------------------------------------- *)
(* Enumeração de cadeias e contagem                                   *)
(* ----------------------------------------------------------------- *)

Fixpoint todas_cadeias (n : nat) : list (list nat) :=
  match n with
  | 0 => [[]]
  | S m => map (cons 0) (todas_cadeias m) ++ map (cons 1) (todas_cadeias m)
  end.

Theorem todas_cadeias_comprimento : forall n,
  List.length (todas_cadeias n) = 2 ^ n.
Proof.
  induction n as [|m IH]; simpl.
  - reflexivity.
  - rewrite app_length, !map_length, IH. lia.
Qed.

Definition cadeias_ate (n : nat) : list (list nat) :=
  flat_map todas_cadeias (seq_ate (S n)).

Definition conta_aceitas (d : DFA) (n : nat) : nat :=
  List.length (filter (aceita d) (todas_cadeias n)).

Definition conta_aceitas_ate (d : DFA) (n : nat) : nat :=
  List.length (filter (aceita d) (cadeias_ate n)).

(* Programação dinâmica sobre a distribuição de estados: outra
   maneira de contar, que concorda com a enumeração nos exemplos. *)
Fixpoint distribui (d : DFA) (dist : list nat) (n : nat) : list nat :=
  match n with
  | 0 => dist
  | S m =>
      let prox := fold_right
        (fun q acc =>
           let c := nth q dist 0 in
           let a1 := passo d q 0 in
           let a2 := passo d q 1 in
           map (fun r => nth r acc 0
                         + (if Nat.eqb r a1 then c else 0)
                         + (if Nat.eqb r a2 then c else 0))
               (seq_ate (dfa_n d)))
        (repeat 0 (dfa_n d)) (seq_ate (dfa_n d)) in
      distribui d prox m
  end.

Definition conta_dp (d : DFA) (n : nat) : nat :=
  let dist0 := map (fun q => if Nat.eqb q (dfa_inicial d) then 1 else 0)
                   (seq_ate (dfa_n d)) in
  let dist := distribui d dist0 n in
  fold_right (fun q acc => (if dfa_final d q then nth q dist 0 else 0) + acc)
             0 (seq_ate (dfa_n d)).

(* ----------------------------------------------------------------- *)
(* Busca em largura: menor cadeia aceita e testemunha de distinção    *)
(* ----------------------------------------------------------------- *)

(* BFS sobre pares de estados (de um ou dois DFAs). Devolve a menor
   cadeia que leva a um par satisfazendo o predicado, se existir.
   O combustível é o número de pares; pares visitados não repetem. *)
Fixpoint bfs_pares2 (d1 d2 : DFA) (alvo : nat -> nat -> bool)
    (fila : list (nat * nat * list nat))
    (visitados : list (nat * nat)) (combustivel : nat)
    : option (list nat) :=
  match combustivel with
  | 0 => None
  | S f =>
      match fila with
      | [] => None
      | (q1, q2, w) :: resto =>
          if alvo q1 q2 then Some w
          else
            let filhos := [(passo d1 q1 0, passo d2 q2 0, w ++ [0]);
                           (passo d1 q1 1, passo d2 q2 1, w ++ [1])] in
            let novos := filter
              (fun t => negb (existsb
                (fun v => Nat.eqb (fst (fst t)) (fst v)
                          && Nat.eqb (snd (fst t)) (snd v))
                visitados))
              filhos in
            bfs_pares2 d1 d2 alvo (resto ++ novos)
                       ((q1, q2) :: visitados) f
      end
  end.

Definition testemunha_distincao (d1 d2 : DFA) : option (list nat) :=
  bfs_pares2 d1 d2
    (fun q1 q2 => xorb (dfa_final d1 q1) (dfa_final d2 q2))
    [(dfa_inicial d1, dfa_inicial d2, [])] []
    (S (dfa_n d1 * dfa_n d2 * 4)).

Definition equivalentes (d1 d2 : DFA) : bool :=
  match testemunha_distincao d1 d2 with
  | None => true
  | Some _ => false
  end.

(* Testemunha de que dois estados do mesmo DFA são distinguíveis
   (Myhill–Nerode finito). *)
Definition testemunha_entre (d : DFA) (q1 q2 : nat) : option (list nat) :=
  bfs_pares2 d d
    (fun a b => xorb (dfa_final d a) (dfa_final d b))
    [(q1, q2, [])] [] (S (dfa_n d * dfa_n d * 4)).

Definition menor_aceita (d : DFA) : option (list nat) :=
  bfs_pares2 d d (fun q _ => dfa_final d q)
    [(dfa_inicial d, dfa_inicial d, [])] [] (S (dfa_n d * dfa_n d * 4)).

Definition linguagem_vazia (d : DFA) : bool :=
  match menor_aceita d with None => true | Some _ => false end.

Definition linguagem_universal (d : DFA) : bool :=
  linguagem_vazia (complemento d).

(* Pares de estados distinguíveis (i < j), com a testemunha. *)
Definition pares_distinguiveis (d : DFA)
    : list (nat * nat * option (list nat)) :=
  flat_map (fun i => map (fun j => (i, j, testemunha_entre d i j))
                          (filter (fun j => i <? j) (seq_ate (dfa_n d))))
           (seq_ate (dfa_n d)).

(* Estados alcançáveis a partir do inicial. *)
Fixpoint alcancaveis_aux (d : DFA) (fronteira vistos : list nat)
    (combustivel : nat) : list nat :=
  match combustivel with
  | 0 => vistos
  | S f =>
      match fronteira with
      | [] => vistos
      | q :: resto =>
          let filhos := filter (fun r => negb (mem_nat r vistos))
                               [passo d q 0; passo d q 1] in
          alcancaveis_aux d (resto ++ filhos) (uniao_conj vistos filhos) f
      end
  end.

Definition alcancaveis (d : DFA) : list nat :=
  alcancaveis_aux d [dfa_inicial d] [dfa_inicial d] (S (dfa_n d * 2)).

(* ----------------------------------------------------------------- *)
(* NFA (com transições épsilon)                                       *)
(* ----------------------------------------------------------------- *)

Record NFA := {
  nfa_n : nat;
  nfa_inicial : nat;
  nfa_final : nat -> bool;
  nfa_trans : nat -> nat -> list nat;
  nfa_eps : nat -> list nat
}.

Definition nfa_de_tabela (n inicial : nat) (finais : list nat)
    (tabela : list (list (list nat))) (eps : list (list nat)) : NFA :=
  {| nfa_n := n;
     nfa_inicial := inicial;
     nfa_final := fun q => mem_nat q finais;
     nfa_trans := fun q s => nth s (nth q tabela []) [];
     nfa_eps := fun q => nth q eps [] |}.

(* Fecho épsilon: iterar a união com os sucessores épsilon até
   estabilizar (combustível = número de estados basta nos exemplos;
   usamos o dobro por segurança). *)
Fixpoint fecho_eps_aux (a : NFA) (s : list nat) (combustivel : nat)
    : list nat :=
  match combustivel with
  | 0 => canonico s
  | S f => fecho_eps_aux a
             (uniao_conj s (flat_map (nfa_eps a) s)) f
  end.

Definition fecho_eps (a : NFA) (s : list nat) : list nat :=
  fecho_eps_aux a s (S (nfa_n a * 2)).

Lemma insere_contem : forall x y l,
  In x l -> In x (insere_ordenado y l).
Proof.
  intros x y l. revert x y. induction l as [|z r IH]; intros x y H; simpl.
  - contradiction.
  - destruct (Nat.leb y z) eqn:E1.
    + destruct (Nat.eqb y z) eqn:E2.
      * exact H.
      * right. exact H.
    + destruct H as [->|H].
      * left. reflexivity.
      * right. apply IH. exact H.
Qed.

Lemma canonico_contem : forall x l, In x l -> In x (canonico l).
Proof.
  intros x l. unfold canonico.
  induction l as [|y r IH]; simpl; intro H.
  - contradiction.
  - destruct H as [->|H].
    + (* x = y: ou x já está no resto canonizado, ou é inserido *)
      destruct (in_dec Nat.eq_dec x (fold_right insere_ordenado [] r))
        as [Hin|Hin].
      * apply insere_contem. exact Hin.
      * (* inserir y numa lista sem y coloca y nela *)
        clear IH. induction (fold_right insere_ordenado [] r)
          as [|z s IHs]; simpl.
        -- left. reflexivity.
        -- destruct (Nat.leb x z) eqn:E1.
           ++ destruct (Nat.eqb x z) eqn:E2.
              ** apply Nat.eqb_eq in E2. subst. exfalso.
                 apply Hin. left. reflexivity.
              ** left. reflexivity.
           ++ right. apply IHs. intro Hin'. apply Hin. right. exact Hin'.
    + apply insere_contem. apply IH. exact H.
Qed.

Lemma uniao_conj_contem_esq : forall x a b,
  In x a -> In x (uniao_conj a b).
Proof.
  intros x a b H. unfold uniao_conj. apply canonico_contem.
  apply in_or_app. left. exact H.
Qed.

Theorem fecho_eps_contem : forall a s x,
  In x s -> In x (fecho_eps a s).
Proof.
  intros a s x H. unfold fecho_eps.
  remember (S (nfa_n a * 2)) as f. clear Heqf.
  revert s H. induction f as [|f IH]; intros s H; simpl.
  - apply canonico_contem. exact H.
  - apply IH. apply uniao_conj_contem_esq. exact H.
Qed.

Definition passo_conjunto (a : NFA) (s : list nat) (simbolo : nat)
    : list nat :=
  fecho_eps a (flat_map (fun q => nfa_trans a q simbolo) s).

Fixpoint corre_nfa (a : NFA) (s : list nat) (w : list nat)
    : list nat :=
  match w with
  | [] => fecho_eps a s
  | simbolo :: r => corre_nfa a (passo_conjunto a (fecho_eps a s) simbolo) r
  end.

Definition conjunto_inicial (a : NFA) : list nat :=
  fecho_eps a [nfa_inicial a].

Definition aceita_nfa (a : NFA) (w : list nat) : bool :=
  existsb (nfa_final a) (corre_nfa a [nfa_inicial a] w).

Fixpoint trajeto_nfa (a : NFA) (s : list nat) (w : list nat)
    : list (list nat) :=
  match w with
  | [] => [fecho_eps a s]
  | simbolo :: r => fecho_eps a s
                    :: trajeto_nfa a (passo_conjunto a (fecho_eps a s) simbolo) r
  end.

(* NFA que termina com abb: adivinha onde o "abb" final começa. *)
Definition nfa_termina_abb : NFA :=
  nfa_de_tabela 4 0 [3]
    [[[0;1];[0]]; [[];[2]]; [[];[3]]; [[];[]]]
    [[];[];[];[]].

(* NFA que contém aba: adivinha o início da ocorrência. *)
Definition nfa_contem_aba : NFA :=
  nfa_de_tabela 4 0 [3]
    [[[0;1];[0]]; [[];[2]]; [[3];[]]; [[3];[3]]]
    [[];[];[];[]].

(* NFA com épsilon: a* ∪ b* — do inicial, épsilon para o laço dos
   a's ou para o laço dos b's. *)
Definition nfa_a_estrela_ou_b_estrela : NFA :=
  nfa_de_tabela 3 0 [1;2]
    [[[];[]]; [[1];[]]; [[];[2]]]
    [[1;2];[];[]].

(* ----------------------------------------------------------------- *)
(* Conversão NFA -> DFA pela construção dos subconjuntos              *)
(* ----------------------------------------------------------------- *)

(* BFS sobre conjuntos alcançáveis a partir do conjunto inicial. *)
Fixpoint subconjuntos_aux (a : NFA) (fila vistos : list (list nat))
    (combustivel : nat) : list (list nat) :=
  match combustivel with
  | 0 => vistos
  | S f =>
      match fila with
      | [] => vistos
      | s :: resto =>
          let filhos := filter (fun t => negb (mem_lista t vistos))
                               [passo_conjunto a s 0;
                                passo_conjunto a s 1] in
          subconjuntos_aux a (resto ++ filhos) (vistos ++ filhos) f
      end
  end.

Definition subconjuntos (a : NFA) : list (list nat) :=
  subconjuntos_aux a [conjunto_inicial a] [conjunto_inicial a]
                   (S (2 ^ nfa_n a * 2)).

Definition dfa_subconjuntos (a : NFA) : DFA :=
  let conjuntos := subconjuntos a in
  let tabela := map (fun s =>
                       [indice_de (passo_conjunto a s 0) conjuntos;
                        indice_de (passo_conjunto a s 1) conjuntos])
                    conjuntos in
  let finais := filter (fun i => existsb (nfa_final a)
                                         (nth i conjuntos []))
                       (seq_ate (List.length conjuntos)) in
  {| dfa_n := List.length conjuntos;
     dfa_inicial := 0;
     dfa_final := fun i => mem_nat i finais;
     dfa_trans := fun i s => nth s (nth i tabela []) i |}.

(* Verificação finita da conversão: NFA e DFA concordam em todas as
   cadeias de comprimento até n. *)
Definition conversao_confere (a : NFA) (n : nat) : bool :=
  let d := dfa_subconjuntos a in
  forallb (fun w => Bool.eqb (aceita_nfa a w) (aceita d w))
          (cadeias_ate n).

(* ----------------------------------------------------------------- *)
(* Minimização de Moore (refinamento de partição)                     *)
(* ----------------------------------------------------------------- *)

(* Assinatura de um estado: [é final?; classe via a; classe via b],
   codificada como lista para reusar eqb_lista/indice_de. *)
Definition assinatura (d : DFA) (classes : list nat) (q : nat)
    : list nat :=
  [(if dfa_final d q then 1 else 0);
   nth (passo d q 0) classes 0;
   nth (passo d q 1) classes 0].

Fixpoint renumera (assinaturas : list (list nat)) (vistos : list (list nat))
    : list nat :=
  match assinaturas with
  | [] => []
  | s :: r =>
      if mem_lista s vistos
      then indice_de s vistos :: renumera r vistos
      else List.length vistos :: renumera r (vistos ++ [s])
  end.

Definition refina (d : DFA) (classes : list nat) : list nat :=
  renumera (map (assinatura d classes) (seq_ate (dfa_n d))) [].

Definition classes_iniciais (d : DFA) : list nat :=
  map (fun q => if dfa_final d q then 1 else 0) (seq_ate (dfa_n d)).

Fixpoint moore_aux (d : DFA) (classes : list nat) (combustivel : nat)
    : list nat :=
  match combustivel with
  | 0 => classes
  | S f =>
      let novas := refina d classes in
      if eqb_lista novas classes then classes
      else moore_aux d novas f
  end.

Definition classes_moore (d : DFA) : list nat :=
  moore_aux d (classes_iniciais d) (S (dfa_n d)).

Definition n_classes (d : DFA) : nat :=
  List.length (canonico (classes_moore d)).

(* DFA minimizado: estados são as classes, na ordem em que aparecem;
   a transição usa o primeiro representante de cada classe. *)
Definition representante_com (d : DFA) (classes_m : list nat)
    (classe : nat) : nat :=
  hd 0 (filter (fun q => Nat.eqb (nth q classes_m 0) classe)
               (seq_ate (dfa_n d))).

Definition representante (d : DFA) (classe : nat) : nat :=
  representante_com d (classes_moore d) classe.

Definition dfa_minimizado (d : DFA) : DFA :=
  let classes_m := classes_moore d in
  let classes := canonico classes_m in
  let reps := map (representante_com d classes_m) classes in
  let indice_classe := fun c =>
        indice_de [c] (map (fun k => [k]) classes) in
  let tabela := map (fun rep =>
                       [indice_classe (nth (passo d rep 0) classes_m 0);
                        indice_classe (nth (passo d rep 1) classes_m 0)])
                    reps in
  let finais := filter (fun i => dfa_final d (nth i reps 0))
                       (seq_ate (List.length classes)) in
  {| dfa_n := List.length classes;
     dfa_inicial := indice_classe (nth (dfa_inicial d) classes_m 0);
     dfa_final := fun i => mem_nat i finais;
     dfa_trans := fun i s => nth s (nth i tabela []) i |}.

Definition minimizacao_confere (d : DFA) (n : nat) : bool :=
  let dmin := dfa_minimizado d in
  forallb (fun w => Bool.eqb (aceita d w) (aceita dmin w))
          (cadeias_ate n).

(* ----------------------------------------------------------------- *)
(* Expressões regulares e derivadas de Brzozowski                     *)
(* ----------------------------------------------------------------- *)

Inductive regex :=
| Vazio : regex
| Eps : regex
| Simb : nat -> regex
| Alt : regex -> regex -> regex
| Cat : regex -> regex -> regex
| Estrela : regex -> regex.

Fixpoint regex_eqb (r s : regex) : bool :=
  match r, s with
  | Vazio, Vazio => true
  | Eps, Eps => true
  | Simb a, Simb b => Nat.eqb a b
  | Alt r1 r2, Alt s1 s2 => regex_eqb r1 s1 && regex_eqb r2 s2
  | Cat r1 r2, Cat s1 s2 => regex_eqb r1 s1 && regex_eqb r2 s2
  | Estrela r1, Estrela s1 => regex_eqb r1 s1
  | _, _ => false
  end.

(* Construtores espertos: as simplificações algébricas óbvias, que
   fazem o conjunto de derivadas de (a|b)*abb fechar em 4 estados. *)
Definition alt_esperto (r s : regex) : regex :=
  match r, s with
  | Vazio, _ => s
  | _, Vazio => r
  | _, _ => if regex_eqb r s then r else Alt r s
  end.

Definition cat_esperto (r s : regex) : regex :=
  match r, s with
  | Vazio, _ => Vazio
  | _, Vazio => Vazio
  | Eps, _ => s
  | _, Eps => r
  | _, _ => Cat r s
  end.

Definition estrela_esperta (r : regex) : regex :=
  match r with
  | Vazio => Eps
  | Eps => Eps
  | Estrela _ => r
  | _ => Estrela r
  end.

Fixpoint anulavel (r : regex) : bool :=
  match r with
  | Vazio => false
  | Eps => true
  | Simb _ => false
  | Alt r1 r2 => anulavel r1 || anulavel r2
  | Cat r1 r2 => anulavel r1 && anulavel r2
  | Estrela _ => true
  end.

Fixpoint derivada (a : nat) (r : regex) : regex :=
  match r with
  | Vazio => Vazio
  | Eps => Vazio
  | Simb b => if Nat.eqb a b then Eps else Vazio
  | Alt r1 r2 => alt_esperto (derivada a r1) (derivada a r2)
  | Cat r1 r2 =>
      let d := cat_esperto (derivada a r1) r2 in
      if anulavel r1 then alt_esperto d (derivada a r2) else d
  | Estrela r1 => cat_esperto (derivada a r1) (Estrela r1)
  end.

Fixpoint derivadas_cadeia (r : regex) (w : list nat) : regex :=
  match w with
  | [] => r
  | a :: resto => derivadas_cadeia (derivada a r) resto
  end.

Definition aceita_regex (r : regex) (w : list nat) : bool :=
  anulavel (derivadas_cadeia r w).

(* A derivada desloca a cadeia: aceitar a·w a partir de r é o mesmo
   que aceitar w a partir da derivada de r por a. *)
Theorem derivada_aceita : forall r a w,
  aceita_regex (derivada a r) w = aceita_regex r (a :: w).
Proof. intros r a w. reflexivity. Qed.

Theorem anulavel_alt : forall r s,
  anulavel (Alt r s) = (anulavel r || anulavel s).
Proof. reflexivity. Qed.

Theorem anulavel_cat : forall r s,
  anulavel (Cat r s) = (anulavel r && anulavel s).
Proof. reflexivity. Qed.

Theorem anulavel_estrela : forall r, anulavel (Estrela r) = true.
Proof. reflexivity. Qed.

Theorem derivada_simbolo : forall a,
  derivada a (Simb a) = Eps.
Proof.
  intro a. simpl. rewrite Nat.eqb_refl. reflexivity.
Qed.

(* Estados do DFA das derivadas (BFS sobre expressões). *)
Fixpoint derivadas_aux (fila vistos : list regex) (combustivel : nat)
    : list regex :=
  match combustivel with
  | 0 => vistos
  | S f =>
      match fila with
      | [] => vistos
      | r :: resto =>
          let filhos := filter
            (fun t => negb (existsb (regex_eqb t) vistos))
            [derivada 0 r; derivada 1 r] in
          derivadas_aux (resto ++ filhos) (vistos ++ filhos) f
      end
  end.

Definition estados_derivadas (r : regex) : list regex :=
  derivadas_aux [r] [r] 64.

(* Expressões de exemplo. *)
Definition re_a : regex := Simb 0.
Definition re_b : regex := Simb 1.
Definition re_termina_abb : regex :=
  Cat (Estrela (Alt re_a re_b)) (Cat re_a (Cat re_b re_b)).
Definition re_ab_estrela : regex := Estrela (Cat re_a re_b).
Definition re_a_estrela_b_estrela : regex :=
  Cat (Estrela re_a) (Estrela re_b).

(* A regex e o DFA concordam em todas as cadeias até o comprimento n
   (verificação finita). *)
Definition regex_confere_dfa (r : regex) (d : DFA) (n : nat) : bool :=
  forallb (fun w => Bool.eqb (aceita_regex r w) (aceita d w))
          (cadeias_ate n).

(* ----------------------------------------------------------------- *)
(* Lema do bombeamento: a^n b^n não é regular (verificação finita)    *)
(* ----------------------------------------------------------------- *)
(* Para cada p, a cadeia s = a^p b^p está na linguagem; toda divisão
   s = xyz com |xy| <= p e |y| >= 1 tem y formado só de a's, e
   bombear (0, 2 ou 3 vezes) sai da linguagem. Verificamos isso
   exaustivamente para p = 1..6 — é a sombra finita da prova geral,
   e o README diz isso com todas as letras. *)

Definition em_anbn (w : list nat) : bool :=
  let na := List.length (filter (fun s => Nat.eqb s 0) w) in
  let nb := List.length (filter (fun s => Nat.eqb s 1) w) in
  Nat.eqb na nb && eqb_lista w (repeat 0 na ++ repeat 1 nb).

(* Divisões (i, j): x = primeiros i, y = próximos j-i, com
   0 <= i < j <= p. *)
Definition divisoes (p : nat) : list (nat * nat) :=
  flat_map (fun i => map (fun j => (i, j))
                         (filter (fun j => (i <? j) && (j <=? p))
                                 (seq_ate (S p))))
           (seq_ate (S p)).

Definition bombeia (s : list nat) (ij : nat * nat) (k : nat)
    : list nat :=
  let (i, j) := ij in
  firstn i s ++ repeat 0 (k * (j - i)) ++ skipn j s.

Definition bombeamento_confere (p : nat) : bool :=
  let s := repeat 0 p ++ repeat 1 p in
  em_anbn s &&
  forallb (fun ij => negb (em_anbn (bombeia s ij 0))
                     && negb (em_anbn (bombeia s ij 2))
                     && negb (em_anbn (bombeia s ij 3)))
          (divisoes p).

(* ----------------------------------------------------------------- *)
(* Gramáticas livres de contexto e CYK (forma normal de Chomsky)      *)
(* ----------------------------------------------------------------- *)
(* Regras binárias A -> B C e terminais A -> s, não-terminais como
   naturais. A tabela CYK guarda, para cada comprimento e posição,
   o conjunto de não-terminais que derivam a subcadeia. *)

Record Gramatica := {
  gram_inicio : nat;
  gram_binarias : list (nat * nat * nat);
  gram_terminais : list (nat * nat)
}.

Definition celula_inicial (g : Gramatica) (s : nat) : list nat :=
  canonico (map fst (filter (fun r => Nat.eqb (snd r) s)
                             (gram_terminais g))).

Definition combina (g : Gramatica) (esq dir : list nat) : list nat :=
  canonico (map (fun r => fst (fst r))
    (filter (fun r => mem_nat (snd (fst r)) esq
                      && mem_nat (snd r) dir)
            (gram_binarias g))).

(* tabela.(L-1).(i) = não-terminais que derivam w[i..i+L). *)
Fixpoint cyk_linhas (g : Gramatica) (w : list nat)
    (tabela : list (list (list nat))) (comprimento restantes : nat)
    : list (list (list nat)) :=
  match restantes with
  | 0 => tabela
  | S r =>
      let n := List.length w in
      let linha := map
        (fun i =>
           fold_right
             (fun k acc =>
                uniao_conj acc
                  (combina g
                     (nth i (nth (k - 1) tabela []) [])
                     (nth (i + k) (nth (comprimento - k - 1) tabela []) [])))
             [] (seq 1 (comprimento - 1)))
        (seq_ate (n - comprimento + 1)) in
      cyk_linhas g w (tabela ++ [linha]) (S comprimento) r
  end.

Definition cyk_tabela (g : Gramatica) (w : list nat)
    : list (list (list nat)) :=
  match w with
  | [] => []
  | _ => cyk_linhas g w [map (celula_inicial g) w] 2 (List.length w - 1)
  end.

Definition cyk_aceita (g : Gramatica) (w : list nat) : bool :=
  match w with
  | [] => false
  | _ => mem_nat (gram_inicio g)
                 (hd [] (nth (List.length w - 1) (cyk_tabela g w) []))
  end.

(* a^n b^n (n >= 1) em CNF: S=0, A=1, B=2, X=3;
   S -> A X | A B;  X -> S B;  A -> a;  B -> b. *)
Definition gram_anbn : Gramatica :=
  {| gram_inicio := 0;
     gram_binarias := [(0,1,3); (0,1,2); (3,0,2)];
     gram_terminais := [(1,0); (2,1)] |}.

(* Parênteses balanceados (não vazios) em CNF: S=0, L=1, R=2, X=3;
   S -> S S | L X | L R;  X -> S R;  L -> (;  R -> ). *)
Definition gram_parenteses : Gramatica :=
  {| gram_inicio := 0;
     gram_binarias := [(0,0,0); (0,1,3); (0,1,2); (3,0,2)];
     gram_terminais := [(1,0); (2,1)] |}.

(* ----------------------------------------------------------------- *)
(* Exemplos conferidos por reflexividade (a suíte embutida)           *)
(* ----------------------------------------------------------------- *)

(* DFA: simulação e trajetos *)
Example ex_paridade_1 : aceita dfa_paridade [0;1;0] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_paridade_2 : aceita dfa_paridade [0;1;1] = false.
Proof. vm_compute. reflexivity. Qed.
Example ex_paridade_vazia : aceita dfa_paridade [] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_termina_abb_1 : aceita dfa_termina_abb [1;0;1;1] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_termina_abb_2 : aceita dfa_termina_abb [0;1;1;0] = false.
Proof. vm_compute. reflexivity. Qed.
Example ex_termina_abb_trajeto :
  trajeto dfa_termina_abb 0 [1;0;1;1] = [0;0;1;2;3].
Proof. vm_compute. reflexivity. Qed.
Example ex_contem_aba_1 : aceita dfa_contem_aba [1;0;1;0;1] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_contem_aba_2 : aceita dfa_contem_aba [0;0;1;1] = false.
Proof. vm_compute. reflexivity. Qed.
Example ex_redundante_aceita : aceita dfa_redundante [0;1;0] = true.
Proof. vm_compute. reflexivity. Qed.

(* Fechos *)
Example ex_complemento :
  aceita (complemento dfa_paridade) [0] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_uniao_estados :
  dfa_n (uniao dfa_paridade dfa_termina_abb) = 8.
Proof. vm_compute. reflexivity. Qed.
Example ex_uniao_aceita :
  aceita (uniao dfa_paridade dfa_termina_abb) [0;1;1] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_intersecao_aceita :
  aceita (intersecao dfa_paridade dfa_termina_abb) [0;0;1;1] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_intersecao_recusa :
  aceita (intersecao dfa_paridade dfa_termina_abb) [0;1;1] = false.
Proof. vm_compute. reflexivity. Qed.
Example ex_uniao_minimizada :
  n_classes (uniao dfa_paridade dfa_termina_abb) = 5.
Proof. vm_compute. reflexivity. Qed.

(* Contagem *)
Example ex_conta_abb : map (conta_aceitas dfa_termina_abb)
                           [0;1;2;3;4;5;6;7;8]
                       = [0;0;0;1;2;4;8;16;32].
Proof. vm_compute. reflexivity. Qed.
Example ex_conta_paridade : map (conta_aceitas dfa_paridade)
                                [0;1;2;3;4;5]
                            = [1;1;2;4;8;16].
Proof. vm_compute. reflexivity. Qed.
Example ex_conta_dp_confere :
  forallb (fun n => Nat.eqb (conta_dp dfa_termina_abb n)
                            (conta_aceitas dfa_termina_abb n))
          [0;1;2;3;4;5;6;7;8;9;10] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_conta_ate : conta_aceitas_ate dfa_termina_abb 6 = 15.
Proof. vm_compute. reflexivity. Qed.

(* Busca: menor aceita, vazia, universal, equivalência *)
Example ex_menor_termina_abb : menor_aceita dfa_termina_abb = Some [0;1;1].
Proof. vm_compute. reflexivity. Qed.
Example ex_menor_paridade : menor_aceita dfa_paridade = Some [].
Proof. vm_compute. reflexivity. Qed.
Example ex_vazia : linguagem_vazia dfa_vazio = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_universal : linguagem_universal dfa_universal = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_nao_universal : linguagem_universal dfa_paridade = false.
Proof. vm_compute. reflexivity. Qed.
Example ex_testemunha_abb_bab :
  testemunha_distincao dfa_termina_abb dfa_termina_bab = Some [0;1;1].
Proof. vm_compute. reflexivity. Qed.
Example ex_equiv_redundante :
  equivalentes dfa_redundante dfa_paridade = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_equiv_contem :
  equivalentes dfa_contem_aba (dfa_minimizado (dfa_subconjuntos nfa_contem_aba))
  = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_alcancaveis : alcancaveis dfa_termina_abb = [0;1;2;3].
Proof. vm_compute. reflexivity. Qed.
Example ex_pares_distinguiveis :
  List.length (filter (fun t => match snd t with Some _ => true | None => false end)
                 (pares_distinguiveis dfa_termina_abb)) = 6.
Proof. vm_compute. reflexivity. Qed.

(* NFA e subconjuntos *)
Example ex_nfa_termina_1 : aceita_nfa nfa_termina_abb [1;0;1;1] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_nfa_termina_2 : aceita_nfa nfa_termina_abb [0;1;0] = false.
Proof. vm_compute. reflexivity. Qed.
Example ex_nfa_trajeto :
  trajeto_nfa nfa_termina_abb [0] [0;1;1]
  = [[0];[0;1];[0;2];[0;3]].
Proof. vm_compute. reflexivity. Qed.
Example ex_fecho_eps :
  conjunto_inicial nfa_a_estrela_ou_b_estrela = [0;1;2].
Proof. vm_compute. reflexivity. Qed.
Example ex_eps_aceita_a : aceita_nfa nfa_a_estrela_ou_b_estrela [0;0;0] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_eps_aceita_b : aceita_nfa nfa_a_estrela_ou_b_estrela [1;1] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_eps_recusa_ab : aceita_nfa nfa_a_estrela_ou_b_estrela [0;1] = false.
Proof. vm_compute. reflexivity. Qed.
Example ex_subconjuntos_abb :
  subconjuntos nfa_termina_abb = [[0];[0;1];[0;2];[0;3]].
Proof. vm_compute. reflexivity. Qed.
Example ex_subconjuntos_aba_n :
  List.length (subconjuntos nfa_contem_aba) = 6.
Proof. vm_compute. reflexivity. Qed.
Example ex_conversao_abb : conversao_confere nfa_termina_abb 9 = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_conversao_aba : conversao_confere nfa_contem_aba 9 = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_conversao_eps :
  conversao_confere nfa_a_estrela_ou_b_estrela 8 = true.
Proof. vm_compute. reflexivity. Qed.

(* Minimização de Moore *)
Example ex_moore_redundante : classes_moore dfa_redundante = [0;0;0;1;1;1].
Proof. vm_compute. reflexivity. Qed.
Example ex_moore_redundante_n : n_classes dfa_redundante = 2.
Proof. vm_compute. reflexivity. Qed.
Example ex_moore_termina_abb : n_classes dfa_termina_abb = 4.
Proof. vm_compute. reflexivity. Qed.
Example ex_moore_subconjuntos_aba :
  n_classes (dfa_subconjuntos nfa_contem_aba) = 4.
Proof. vm_compute. reflexivity. Qed.
Example ex_minimizacao_redundante : minimizacao_confere dfa_redundante 9 = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_minimizacao_termina : minimizacao_confere dfa_termina_abb 9 = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_minimizacao_subconjuntos :
  minimizacao_confere (dfa_subconjuntos nfa_contem_aba) 8 = true.
Proof. vm_compute. reflexivity. Qed.

(* Regex e derivadas *)
Example ex_regex_aceita : aceita_regex re_termina_abb [1;0;1;1] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_regex_recusa : aceita_regex re_termina_abb [0;1;0] = false.
Proof. vm_compute. reflexivity. Qed.
Example ex_regex_ab_estrela : aceita_regex re_ab_estrela [0;1;0;1] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_regex_ab_estrela_recusa : aceita_regex re_ab_estrela [0;1;0] = false.
Proof. vm_compute. reflexivity. Qed.
Example ex_derivadas_termina_abb :
  List.length (estados_derivadas re_termina_abb) = 4.
Proof. vm_compute. reflexivity. Qed.
Example ex_derivadas_ab_estrela :
  List.length (estados_derivadas re_ab_estrela) = 3.
Proof. vm_compute. reflexivity. Qed.
Example ex_regex_confere_dfa : regex_confere_dfa re_termina_abb dfa_termina_abb 9 = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_regex_a_b :
  aceita_regex re_a_estrela_b_estrela [0;0;1;1;1] = true.
Proof. vm_compute. reflexivity. Qed.

(* Bombeamento *)
Example ex_anbn_1 : em_anbn [0;0;1;1] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_anbn_2 : em_anbn [0;0;0;1;1] = false.
Proof. vm_compute. reflexivity. Qed.
Example ex_divisoes : map (fun p => List.length (divisoes p)) [1;2;3;4;5;6]
                       = [1;3;6;10;15;21].
Proof. vm_compute. reflexivity. Qed.
Example ex_bombeamento :
  forallb bombeamento_confere [1;2;3;4;5;6] = true.
Proof. vm_compute. reflexivity. Qed.

(* CYK *)
Example ex_cyk_ab : cyk_aceita gram_anbn [0;1] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_cyk_aabb : cyk_aceita gram_anbn [0;0;1;1] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_cyk_aaabbb : cyk_aceita gram_anbn [0;0;0;1;1;1] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_cyk_recusa_1 : cyk_aceita gram_anbn [0;0;1] = false.
Proof. vm_compute. reflexivity. Qed.
Example ex_cyk_recusa_2 : cyk_aceita gram_anbn [0;0;0;1;1] = false.
Proof. vm_compute. reflexivity. Qed.
Example ex_cyk_parenteses_1 : cyk_aceita gram_parenteses [0;1] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_cyk_parenteses_2 :
  cyk_aceita gram_parenteses [0;0;1;1] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_cyk_parenteses_3 :
  cyk_aceita gram_parenteses [0;1;0;0;1;1] = true.
Proof. vm_compute. reflexivity. Qed.
Example ex_cyk_parenteses_recusa :
  cyk_aceita gram_parenteses [0;0;1] = false.
Proof. vm_compute. reflexivity. Qed.
Example ex_cyk_tabela_aabb :
  cyk_tabela gram_anbn [0;0;1;1]
  = [[[1];[1];[2];[2]]; [[];[0];[]]; [[];[3]]; [[0]]].
Proof. vm_compute. reflexivity. Qed.

(* Sem axiomas escondidos: o comando abaixo imprime
   "Closed under the global context" para cada teorema. *)
Print Assumptions corre_app.
Print Assumptions aceita_uniao.
Print Assumptions paridade_correta.
Print Assumptions derivada_aceita.
Print Assumptions fecho_eps_contem.
