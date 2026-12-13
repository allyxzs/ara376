# ARA 376 — Linguagens formais e autômatos em Coq

![logo](assets/logo.svg)

**A fita passa, o estado fica**

![demo](assets/demo.gif)

Um agente de linguagens formais escrito em **Coq** — e, como Coq é
também um assistente de provas, os resultados não são só calculados:
os principais são **provados**, e o verificador de tipos confere cada
teorema a cada compilação. Se uma prova quebrasse, o programa nem
compilaria. O executável nasce da extração do núcleo Coq para OCaml
(`build/nucleo.ml`), ligada a um driver mínimo de 45 linhas que só
converte argumentos e imprime a resposta.

A identidade visual é a do telegrama datilografado: papel creme com
furos de picote, cabeçalho com filetes duplos, fita de máquina de
escrever, o carimbo **PROVADO** torto no canto e o texto encerrado
com STOP, como manda o ofício.

![print](assets/print.png)

## O que ele calcula

| Pergunta | Resposta do ARA 376 |
|---|---|
| O DFA de paridade aceita o quê, exatamente? | As cadeias com número par de a's — **provado** por indução (`paridade_correta`), não só testado. |
| Quantos estados para "termina com abb"? | 4, e é o mínimo: os 6 pares de estados são distinguíveis (Myhill–Nerode), cada um com sua testemunha. Menor cadeia aceita: `abb`. |
| NFA vira DFA sem mudar a linguagem? | Pela construção dos subconjuntos: "contém aba" tem 6 conjuntos alcançáveis (de 16 possíveis) e confere com o NFA em todas as 1.023 cadeias de comprimento ≤ 9. |
| Dá para encolher um DFA? | Moore funde o que nenhuma cadeia distingue: paridade com fase módulo 3 vai de 6 para 2 estados; os 6 subconjuntos de "contém aba" viram 4; a união paridade ∪ termina-abb, 8 do produto, minimiza para 5. |
| Dois DFAs aceitam a mesma linguagem? | Busca em largura no produto acha a menor testemunha: termina-abb × termina-bab são separados por `abb`; termina-abb × contém-abb, por `abba`. Sem testemunha, são equivalentes. |
| E os fechos das regulares? | Complemento, união e interseção por produto — com **teoremas** `aceita_complemento`, `aceita_uniao` e `aceita_intersecao` valendo para todo autômato e toda cadeia. |
| Expressão regular vira autômato como? | Derivadas de Brzozowski: as derivadas de `(a\|b)*abb` fecham em 4 estados, os mesmos do DFA feito à mão; `(ab)*` fecha em 3 (incluindo o ∅). |
| Por que a^n b^n não é regular? | Lema do bombeamento: para p = 1..6, todas as divisões de a^p b^p com \|xy\| ≤ p quebram ao bombear 0, 2 e 3 vezes (21 divisões só para p = 6). É a sombra finita da prova geral — dizemos isso sem disfarce. |
| E quem conta a^n b^n? | Uma gramática livre de contexto, via CYK: `aaabbb` aceita, `aaabb` recusa; parênteses balanceados idem, `(())` e `()(())` aceitos, `(()` recusado. |
| Quantas cadeias de comprimento n terminam com abb? | 0, 0, 0, 1, 2, 4, 8, 16, 32, 64, 128 para n = 0..10 — dobra sempre: sufixo fixo, prefixo livre, 2^(n−3). |

![gráfico](assets/grafico.svg)

## Como rodar

Pré-requisitos: Coq 8.18 e OCaml (no Ubuntu 24.04:
`sudo apt install coq ocaml`). O lançador também aceita uma extração
local dos pacotes em `~/coq-ara376` (sem instalar nada no sistema)
ou o caminho em `$COQC`.

```sh
chmod +x bin/ara376
./bin/ara376 demo        # compila e prova na primeira execução (~10 s)
make test                # 86 verificações da interface
make serve               # página-telegrama em http://127.0.0.1:3760/
```

A compilação roda `coqc src/Automatos.v` (conferindo provas e os 74
`Example`), depois `coqc src/Main.v`, que extrai `build/nucleo.ml`,
e por fim `ocamlopt` liga a extração ao driver `src/main.ml`.

## Comandos

```text
$ ./bin/ara376 --version
ARA 376 1.0.0
```

```text
$ ./bin/ara376 demo
ARA 376 — Linguagens formais e autômatos em Coq
A fita passa, o estado fica

DFA termina com abb (4 estados): babb ACEITA, trajeto q0 → q0 → q1 → q2 → q3
DFA paridade de a's: aba ACEITA (provado: aceita sse #a é par)
NFA termina com abb adivinha o começo: abb ACEITA, conjuntos {0} → {0, 1} → {0, 2} → {0, 3}
Subconjuntos: contém-aba tem 6 conjuntos alcançáveis, Moore funde para 4 estados
Minimização: paridade com fase (6 estados) vira 2 estados
Equivalência: termina-abb × termina-bab separados por abb
Regex (a|b)*abb: derivadas fecham em 4 estados, como o DFA
Bombeamento: a^p b^p quebra em todas as divisões, p = 1..6 (21 divisões só para p = 6)
CYK: aaabbb ACEITA, (()) ACEITA
Contagem termina-abb n=3..8: 1, 2, 4, 8, 16, 32 (dobra: sufixo fixo, prefixo livre)
Fechos provados: complemento, união e interseção por produto

STOP. A fita acabou, o estado ficou. STOP
```

| Comando | O que mostra |
|---|---|
| `dfa` | Simulação e trajetos, linguagem vazia/universal, pares distinguíveis |
| `nfa` | Adivinhação, conjuntos de estados e fecho épsilon (a\* ∪ b\*) |
| `subconjuntos` | Conversão NFA → DFA conjunto a conjunto, com conferência exaustiva |
| `minimizacao` | Refinamento de Moore: classes, fusões e conferência |
| `equivalencia` | Menor testemunha que separa dois DFAs (busca no produto) |
| `fechos` | Complemento, união e interseção — os teoremas em ação |
| `regex` | Derivadas de Brzozowski e o DFA das derivadas |
| `bombeamento` | Por que a^n b^n não é regular, divisão por divisão |
| `cyk` | Gramáticas em forma normal de Chomsky e a tabela CYK |
| `contagem` | Cadeias aceitas por comprimento, enumeração × programação dinâmica |
| `provas` | O que está provado em Coq, e como |
| `grafico` | O SVG acima (byte a byte igual a `assets/grafico.svg`) |
| `pagina` | O HTML da página-telegrama |
| `api <nome> [x]` | JSON (abaixo) |
| `ajuda` | Lista de comandos |

```text
$ ./bin/ara376 subconjuntos
Construção dos subconjuntos — NFA vira DFA, conjunto a conjunto

Termina com abb: 4 conjuntos alcançáveis (de 2^4 = 16 possíveis)
  q0 = {0}  --a--> q1   --b--> q0
  q1 = {0, 1}  --a--> q1   --b--> q2
  q2 = {0, 2}  --a--> q1   --b--> q3
  q3 = {0, 3}* --a--> q1   --b--> q0
  confere com o NFA em todas as cadeias de comprimento ≤ 9: sim
...
```

## Web e API

`make serve` sobe um despachante mínimo em Python (só biblioteca
padrão) escutando **só em 127.0.0.1:3760**. Ele não calcula nada:
chama `bin/ara376 pagina|api ...` e devolve o que o núcleo Coq
gerou. Parâmetro inválido → 400, rota desconhecida → 404, método
diferente de GET → 405.

| Rota | Resposta |
|---|---|
| `GET /` | Página-telegrama (HTML gerado pelo núcleo) |
| `GET /api/resumo` | Resumo do projeto em JSON |
| `GET /api/dfa?nome=paridade\|termina-abb\|contem-aba\|redundante` | Estados, finais, menor aceita, minimizado |
| `GET /api/nfa?nome=termina-abb\|contem-aba\|eps` | Subconjuntos, minimizado, conferência |
| `GET /api/minimizacao` | Antes/depois de Moore nos exemplos |
| `GET /api/regex` | Derivadas e estados de `(a\|b)*abb` e `(ab)*` |
| `GET /api/bombeamento` | Divisões por p e o veredito |
| `GET /api/cyk?cadeia=aabb` | CYK nas duas gramáticas |

```text
$ curl -s http://127.0.0.1:3760/api/resumo
{"projeto":"ARA 376","tema":"linguagens formais e autômatos","linguagem":"Coq","slogan":"A fita passa, o estado fica","menor_termina_abb":"abb","subconjuntos_contem_aba":6,"minimizado_contem_aba":4,"derivadas_termina_abb":4,"aceitas_termina_abb_n8":32}
```

## Provas

Gerais, para todo autômato e toda cadeia (em `src/Automatos.v`):

- `corre_app` — correr `w1 ++ w2` é correr `w1` e depois `w2`;
- `determinismo` e `trajeto_comprimento` — a transição é função, o
  trajeto é único e tem |w| + 1 estados;
- `aceita_complemento` e `complemento_involutivo`;
- `corre_produto`, `aceita_uniao`, `aceita_intersecao` — o produto
  simula os dois DFAs em paralelo (a codificação de pares
  `q1 * n2 + q2` é desfeita com divisão e resto);
- `paridade_correta` — o DFA de paridade aceita se e somente se o
  número de a's é par (indução generalizando o estado);
- `derivada_aceita` — aceitar `a :: w` a partir de `r` é aceitar `w`
  a partir da derivada de Brzozowski;
- `fecho_eps_contem` — o fecho épsilon contém o conjunto original;
- `todas_cadeias_comprimento` — há 2^n cadeias de comprimento n.

Finitas exaustivas, como `Example` conferidos a cada compilação:
conversão por subconjuntos e minimização conferem com os originais
em todas as cadeias até comprimento 8–9, a regex confere com o DFA,
o CYK nos exemplos e o bombeamento para p = 1..6. No fim de
`Automatos.v`, `Print Assumptions` confirma: **nenhum axioma** além
da biblioteca padrão — os cinco teoremas principais estão
"Closed under the global context".

## Testes

```sh
make test
# 86/86 testes passaram
```

São 86 verificações de interface em `tests/testes.sh` (âncoras
numéricas conferidas antes em Python), além dos 74 `Example` e dos
teoremas que o `coqc` confere ao compilar o núcleo. O gráfico é
determinístico: `./bin/ara376 grafico` reproduz
`assets/grafico.svg` byte a byte, e o CI confere isso com
`git diff --exit-code`.

## Estrutura

```text
ara376/
├── bin/ara376              lançador: acha o coqc, compila, extrai, liga
├── src/
│   ├── Automatos.v         núcleo: DFA/NFA, subconjuntos, Moore,
│   │                       derivadas, bombeamento, CYK e as provas
│   ├── Main.v              comandos, demo, página, gráfico, API JSON
│   ├── main.ml             driver OCaml mínimo (conversão de tipos)
│   └── servidor.py         despachante HTTP (só stdlib, 127.0.0.1)
├── tests/testes.sh         86 verificações de interface
├── tools/make_gifs.py      gera demo.gif e print.png (PIL)
├── assets/                 logo.svg, grafico.svg, demo.gif, print.png
├── Makefile                build, test, demo, grafico, serve, clean
└── .github/workflows/ci.yml
```

Linguagem principal: Coq.

## Ressalvas honestas

- O alfabeto de trabalho é {a, b} (a gramática de parênteses reusa
  os mesmos dois símbolos como `(` e `)`). As construções são
  gerais nos estados, mas as buscas e tabelas iteram sobre os dois
  símbolos.
- Conversão por subconjuntos, minimização de Moore e CYK são
  verificados exaustivamente nos casos finitos indicados, não
  provados para todo autômato — as provas gerais são as listadas
  acima. A equivalência por busca no produto é exata (o produto é
  finito e cada par é visitado uma vez), mas esse fato é argumentado
  no texto, não formalizado como teorema.
- O bombeamento é verificado para p = 1..6; o argumento para p
  arbitrário está no comando `bombeamento`, em prosa.
- Números são `nat` unário do Coq extraído; as contagens vão até
  centenas, sem problema. Não é um motor para autômatos grandes.
- A extração gera tipos próprios (`string` como lista de `ascii`,
  `nat` unário); o driver `src/main.ml` faz a conversão. Nenhuma
  lógica mora nele.

## Licença

MIT — veja [LICENSE](LICENSE).
