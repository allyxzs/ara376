# Changelog

## 1.0.0 — 2026-12-13

- Lançamento do ARA 376: linguagens formais e autômatos em Coq
  (núcleo e provas em `src/Automatos.v`, interface em `src/Main.v`,
  executável por extração para OCaml ligada a um driver mínimo).
- DFA/NFA com épsilon, construção dos subconjuntos, minimização de
  Moore, equivalência por busca no produto, fechos (complemento,
  união, interseção), expressões regulares com derivadas de
  Brzozowski, lema do bombeamento para a^n b^n e CYK para
  gramáticas livres de contexto em forma normal de Chomsky.
- Provas gerais em Coq: `corre_app`, determinismo, complemento,
  produto/união/interseção, correção do DFA de paridade, derivada
  de Brzozowski, fecho épsilon e contagem de cadeias — sem axiomas
  além da biblioteca padrão (`Print Assumptions` no fim do núcleo).
  Conversão, minimização, CYK e bombeamento verificados
  exaustivamente nos casos finitos indicados (74 `Example`).
- CLI com comandos, demo determinística, página-telegrama e API
  JSON geradas pelo núcleo; servidor despachante em Python só em
  127.0.0.1:3760.
