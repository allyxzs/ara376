(* Driver mínimo do ARA 376.
   Toda a lógica — autômatos, provas, textos, HTML, SVG e JSON — vive
   em Coq (src/Automatos.v + src/Main.v) e chega aqui por extração
   para OCaml (build/nucleo.ml). Este arquivo só converte argumentos
   e resposta entre os tipos do OCaml e os tipos extraídos do Coq
   (string como lista de ascii de 8 bits, nat unário), imprime a
   resposta e devolve o código de saída do núcleo. *)

let ascii_de_char (c : char) : Nucleo.ascii =
  let n = Char.code c in
  let bit k = n land (1 lsl k) <> 0 in
  Nucleo.Ascii (bit 0, bit 1, bit 2, bit 3, bit 4, bit 5, bit 6, bit 7)

let char_de_ascii (a : Nucleo.ascii) : char =
  let Nucleo.Ascii (b0, b1, b2, b3, b4, b5, b6, b7) = a in
  let v b k = if b then 1 lsl k else 0 in
  Char.chr
    (v b0 0 + v b1 1 + v b2 2 + v b3 3 + v b4 4 + v b5 5 + v b6 6
   + v b7 7)

let rec string_coq_de_ocaml (s : string) : Nucleo.string =
  if s = "" then Nucleo.EmptyString
  else
    Nucleo.String
      (ascii_de_char s.[0],
       string_coq_de_ocaml (String.sub s 1 (String.length s - 1)))

let rec ocaml_de_string_coq (s : Nucleo.string) : string =
  match s with
  | Nucleo.EmptyString -> ""
  | Nucleo.String (c, resto) ->
      String.make 1 (char_de_ascii c) ^ ocaml_de_string_coq resto

let rec int_de_nat = function
  | Nucleo.O -> 0
  | Nucleo.S n -> 1 + int_de_nat n

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  let (codigo, texto) =
    Nucleo.executar (List.map string_coq_de_ocaml args)
  in
  print_string (ocaml_de_string_coq texto);
  flush stdout;
  exit (int_de_nat codigo)
