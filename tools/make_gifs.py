#!/usr/bin/env python3
"""Gera assets/demo.gif e assets/print.png (820x460) a partir da
saída REAL de `./bin/ara376 demo`, desenhada como telegrama datilografado:
papel creme com furos de picote, fita de máquina de escrever e
carimbo vermelho PROVADO. Só PIL + fontes DejaVu do sistema.
O GIF datilografa linha a linha (~15 s) e segura o quadro final.
"""
import os
import subprocess

from PIL import Image, ImageDraw, ImageFont

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LARGURA, ALTURA = 820, 460
FUNDO = (216, 205, 180)
PAPEL = (243, 234, 216)
TINTA = (51, 48, 42)
SEPIA = (138, 109, 59)
CINZA = (107, 98, 80)
VERMELHO = (122, 59, 46)

FONTE_MONO = "/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf"
FONTE_MONO_B = "/usr/share/fonts/truetype/dejavu/DejaVuSansMono-Bold.ttf"


def carimbo():
    """Carimbo PROVADO, inclinado, com transparência."""
    img = Image.new("RGBA", (244, 64), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    d.rectangle([3, 3, 240, 60], outline=VERMELHO + (255,), width=4)
    d.rectangle([10, 10, 233, 53], outline=VERMELHO + (255,), width=2)
    fonte = ImageFont.truetype(FONTE_MONO_B, 27)
    texto = "P R O V A D O"
    caixa = d.textbbox((0, 0), texto, font=fonte)
    d.text(((244 - (caixa[2] - caixa[0])) / 2 - caixa[0],
            (64 - (caixa[3] - caixa[1])) / 2 - caixa[1]),
           texto, font=fonte, fill=VERMELHO + (255,))
    return img.rotate(6, expand=True, resample=Image.BICUBIC)


CARIMBO = carimbo()


def folha():
    img = Image.new("RGB", (LARGURA, ALTURA), FUNDO)
    d = ImageDraw.Draw(img)
    d.rectangle([26, 18, LARGURA - 26, ALTURA - 18], fill=PAPEL,
                outline=(179, 165, 130), width=1)
    # furos de picote nas bordas superior e inferior do telegrama
    for x in range(46, LARGURA - 30, 26):
        d.ellipse([x, 12, x + 11, 23], fill=FUNDO)
        d.ellipse([x, ALTURA - 23, x + 11, ALTURA - 12], fill=FUNDO)
    # cabeçalho do telegrama
    d.line([(52, 44), (LARGURA - 52, 44)], fill=SEPIA, width=3)
    d.line([(52, 50), (LARGURA - 52, 50)], fill=SEPIA, width=1)
    fonte = ImageFont.truetype(FONTE_MONO, 14)
    d.text((52, 58), "TELEGRAMA Nº 376 · VIA COQ · ALFABETO {a, b} · PARE",
           font=fonte, fill=CINZA)
    d.text((52, 80), "$ ./bin/ara376 demo", font=fonte, fill=CINZA)
    return img


def desenha(img, linhas):
    d = ImageDraw.Draw(img)
    y = 112
    for i, linha in enumerate(linhas):
        if i == 0:
            fonte = ImageFont.truetype(FONTE_MONO_B, 17)
        elif i == 1:
            fonte = ImageFont.truetype(FONTE_MONO, 15)
        else:
            fonte = ImageFont.truetype(FONTE_MONO, 13.5)
        d.text((52, y), linha, font=fonte, fill=TINTA)
        y += 21 if i < 2 else 19.5
    return img


def main():
    saida = subprocess.run(
        [os.path.join(RAIZ, "bin", "ara376"), "demo"],
        capture_output=True, text=True, check=True).stdout
    linhas = saida.rstrip("\n").split("\n")

    # print.png: quadro final completo, com carimbo
    img = desenha(folha(), linhas)
    img.paste(CARIMBO, (LARGURA - 312, 352), CARIMBO)
    img.save(os.path.join(RAIZ, "assets", "print.png"))

    # demo.gif: datilografa linha a linha, carimbo no fim, segura ~4 s
    quadros = []
    duracoes = []
    for k in range(1, len(linhas) + 1):
        quadros.append(desenha(folha(), linhas[:k]))
        duracoes.append(650)
    final = desenha(folha(), linhas)
    final.paste(CARIMBO, (LARGURA - 312, 352), CARIMBO)
    quadros.append(final)
    duracoes.append(4200)
    quadros[0].save(
        os.path.join(RAIZ, "assets", "demo.gif"),
        save_all=True, append_images=quadros[1:],
        duration=duracoes, loop=0)
    print("demo.gif: %d quadros, %.1f s" % (len(quadros),
                                            sum(duracoes) / 1000.0))
    print("print.png: %dx%d" % (LARGURA, ALTURA))


if __name__ == "__main__":
    main()
