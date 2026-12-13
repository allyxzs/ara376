#!/bin/sh
# testes.sh — harness do ARA 376 (sh puro, sem framework).
# Cada verificação roda o binário extraído do Coq e confere um trecho
# exato da saída (âncoras conferidas antes em Python). Os 74 Example
# de src/Automatos.v já foram conferidos pelo coqc na compilação;
# aqui vão as âncoras da interface. Sai com 0 se tudo passar.
set -u
DIR=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$DIR" || exit 1
BIN=./bin/ara376
TOTAL=0
FALHAS=0

confere() {
  nome=$1; trecho=$2; shift 2
  TOTAL=$((TOTAL + 1))
  saida=$("$@" 2>/dev/null)
  codigo=$?
  if [ "$codigo" -ne 0 ]; then
    echo "FALHOU: $nome (código $codigo)"
    FALHAS=$((FALHAS + 1))
    return
  fi
  case "$saida" in
    *"$trecho"*) ;;
    *)
      echo "FALHOU: $nome (não achei: $trecho)"
      FALHAS=$((FALHAS + 1))
      ;;
  esac
}

confere_codigo() {
  nome=$1; esperado=$2; shift 2
  TOTAL=$((TOTAL + 1))
  "$@" >/dev/null 2>&1
  codigo=$?
  if [ "$codigo" -ne "$esperado" ]; then
    echo "FALHOU: $nome (código $codigo, esperado $esperado)"
    FALHAS=$((FALHAS + 1))
  fi
}

# versão e demo
confere "versão" "ARA 376 1.0.0" $BIN --version
TOTAL=$((TOTAL + 1))
if [ "$($BIN demo)" != "$($BIN demo)" ]; then
  echo "FALHOU: demo determinística"
  FALHAS=$((FALHAS + 1))
fi
confere "demo título" "Linguagens formais e autômatos em Coq" $BIN demo
confere "demo slogan" "A fita passa, o estado fica" $BIN demo
confere "demo dfa" "babb ACEITA, trajeto q0 → q0 → q1 → q2 → q3" $BIN demo
confere "demo nfa" "conjuntos {0} → {0, 1} → {0, 2} → {0, 3}" $BIN demo
confere "demo subconjuntos" "contém-aba tem 6 conjuntos alcançáveis, Moore funde para 4 estados" $BIN demo
confere "demo minimização" "paridade com fase (6 estados) vira 2 estados" $BIN demo
confere "demo equivalência" "separados por abb" $BIN demo
confere "demo regex" "derivadas fecham em 4 estados" $BIN demo
confere "demo bombeamento" "21 divisões só para p = 6" $BIN demo
confere "demo cyk" "aaabbb ACEITA, (()) ACEITA" $BIN demo
confere "demo contagem" "n=3..8: 1, 2, 4, 8, 16, 32" $BIN demo
confere "demo stop" "STOP. A fita acabou, o estado ficou. STOP" $BIN demo

# dfa
confere "dfa paridade aceita" "aba  ACEITA" $BIN dfa
confere "dfa paridade recusa" "abb  RECUSA" $BIN dfa
confere "dfa vazia aceita" "ε  ACEITA" $BIN dfa
confere "dfa menor" "menor cadeia aceita: abb" $BIN dfa
confere "dfa vazia/universal" "dfa_vazio: sim   universal? dfa_universal: sim" $BIN dfa
confere "dfa alcançáveis" "Estados alcançáveis de termina-abb: {0, 1, 2, 3}" $BIN dfa
confere "dfa myhill-nerode" "Pares de estados distinguíveis em termina-abb: 6 de 6" $BIN dfa

# nfa
confere "nfa aceita" "abb    ACEITA" $BIN nfa
confere "nfa recusa" "aba    RECUSA" $BIN nfa
confere "nfa contém" "baba   ACEITA" $BIN nfa
confere "nfa fecho eps" "fecho épsilon de {q0} = {0, 1, 2}" $BIN nfa
confere "nfa eps recusa ab" "ab     RECUSA" $BIN nfa

# subconjuntos
confere "subconjuntos abb" "Termina com abb: 4 conjuntos alcançáveis (de 2^4 = 16 possíveis)" $BIN subconjuntos
confere "subconjuntos aba" "Contém aba: 6 conjuntos alcançáveis" $BIN subconjuntos
confere "subconjuntos q3" "q3 = {0, 1, 3}*" $BIN subconjuntos
confere "subconjuntos confere" "confere com o NFA em todas as cadeias de comprimento ≤ 9: sim" $BIN subconjuntos
confere "subconjuntos eps" "com épsilon (a* ∪ b*): 4 conjuntos" $BIN subconjuntos

# minimização
confere "moore classes" "classes 0, 0, 0, 1, 1, 1 → 2 estados" $BIN minimizacao
confere "moore já mínimo" "Termina com abb: 4 estados → 4" $BIN minimizacao
confere "moore subconjuntos" "Contém aba via subconjuntos: 6 estados → 4" $BIN minimizacao
confere "moore união" "8 estados do produto → 5 minimizados" $BIN minimizacao

# equivalência e fechos
confere "equivalência testemunha" "menor testemunha que os separa: abb" $BIN equivalencia
confere "equivalência redundante" "redundante (6 estados) × paridade (2): equivalentes? sim" $BIN equivalencia
confere "equivalência contém" "contém-aba (DFA direto) × contém-aba (NFA→subconjuntos→Moore): sim" $BIN equivalencia
confere "equivalência abba" "termina-abb × contém-abb: equivalentes? não, testemunha: abba" $BIN equivalencia
confere "fechos complemento" "complemento aceita a: ACEITA" $BIN fechos
confere "fechos união" "paridade ∪ termina-abb: 8 estados; abb ACEITA" $BIN fechos
confere "fechos interseção" "aabb ACEITA, abb RECUSA" $BIN fechos

# regex
confere "regex derivada a" "derivada por a: ((a|b)*abb|bb)" $BIN regex
confere "regex derivada b" "derivada por b: (a|b)*abb" $BIN regex
confere "regex estados" "estados do DFA das derivadas: 4" $BIN regex
confere "regex ab estrela" "(ab)* : 3 estados de derivadas" $BIN regex
confere "regex confere" "confere com o DFA termina-abb até comprimento 9: sim" $BIN regex

# bombeamento
confere "bombeamento p1" "p = 1: s = ab, 1 divisões" $BIN bombeamento
confere "bombeamento p3" "p = 3: s = aaabbb, 6 divisões" $BIN bombeamento
confere "bombeamento p6" "p = 6: s = aaaaaabbbbbb, 21 divisões" $BIN bombeamento
confere "bombeamento honesto" "sombra finita da prova geral (p até 6)" $BIN bombeamento

# cyk
confere "cyk aabb" "aabb ACEITA" $BIN cyk
confere "cyk tabela" "A  A  B  B" $BIN cyk
confere "cyk aaabbb" "aaabbb ACEITA, aaabb RECUSA, abab RECUSA" $BIN cyk
confere "cyk parênteses" "(()) ACEITA, ()(()) ACEITA, (() RECUSA" $BIN cyk

# contagem
confere "contagem abb" "termina com abb:      0  0  0  1  2  4  8  16  32  64  128" $BIN contagem
confere "contagem paridade" "paridade de a's:      1  1  2  4  8  16  32  64  128  256  512" $BIN contagem
confere "contagem dp" "programação dinâmica concordam" $BIN contagem
confere "contagem até 6" "Aceitas de comprimento ≤ 6 em termina-abb: 15" $BIN contagem

# provas
confere "provas corre_app" "corre_app" $BIN provas
confere "provas paridade" "paridade_correta" $BIN provas
confere "provas derivada" "derivada_aceita" $BIN provas
confere "provas axiomas" "nenhum axioma além da biblioteca padrão" $BIN provas

# gráfico e página
TOTAL=$((TOTAL + 1))
if [ "$($BIN grafico)" != "$(cat assets/grafico.svg)" ]; then
  echo "FALHOU: grafico byte a byte com assets/grafico.svg"
  FALHAS=$((FALHAS + 1))
fi
confere "grafico svg" "<svg xmlns=" $BIN grafico
confere "grafico título" "CADEIAS QUE TERMINAM COM abb" $BIN grafico
confere "página telegrama" "TELEGRAMA Nº 376" $BIN pagina
confere "página carimbo" "PROVADO" $BIN pagina
confere "página slogan" "A fita passa, o estado fica" $BIN pagina
confere "página api" "/api/resumo" $BIN pagina

# API JSON
confere "api resumo" "\"projeto\":\"ARA 376\"" $BIN api resumo
confere "api resumo linguagem" "\"linguagem\":\"Coq\"" $BIN api resumo
confere "api resumo subconjuntos" "\"subconjuntos_contem_aba\":6" $BIN api resumo
confere "api resumo derivadas" "\"derivadas_termina_abb\":4" $BIN api resumo
confere "api dfa" "\"nome\":\"termina-abb\",\"estados\":4" $BIN api dfa termina-abb
confere "api dfa menor" "\"menor_aceita\":\"abb\"" $BIN api dfa termina-abb
confere "api nfa eps" "\"nome\":\"eps\",\"estados\":3,\"subconjuntos\":4" $BIN api nfa eps
confere "api minimização" "\"redundante_antes\":6,\"redundante_depois\":2" $BIN api minimizacao
confere "api regex" "\"estados_derivadas\":4" $BIN api regex
confere "api bombeamento" "\"divisoes\":[1,3,6,10,15,21]" $BIN api bombeamento
confere "api cyk" "\"cadeia\":\"aabb\",\"anbn\":true" $BIN api cyk aabb
confere_codigo "api dfa inválido sai 2" 2 $BIN api dfa errado
confere_codigo "api cadeia inválida sai 2" 2 $BIN api cyk abc
confere_codigo "api rota desconhecida sai 3" 3 $BIN api nada
confere_codigo "comando desconhecido sai 2" 2 $BIN voar
confere "ajuda" "uso: ./bin/ara376 <comando>" $BIN ajuda

echo "$((TOTAL - FALHAS))/$TOTAL testes passaram"
[ "$FALHAS" -eq 0 ]
