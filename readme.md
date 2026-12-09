# Reading Goucher’s BM4 analysis of $Z_2$

[한국어 안내](#한국어-안내)

Adam P. Goucher’s AI-assisted Lean proof identifies the proof-theoretic ordinal of full second-order arithmetic ($Z_2$) with the order type of BM4, the fourth version of the Bashicu Matrix System (BMS). The four notes here focus on the upper-bound argument. References to the Lean code follow revision `fd800ec`. [Goucher’s Lean repository][lean]

**ChatGPT 6.2 Astra wrote all four notes.** I am sharing them as a companion to the Lean source. My own understanding of the argument is incomplete, and I cannot guarantee that the notes can be read on their own.

I would also like to thank [Soonwon Moon](https://sf.snu.ac.kr/soonwon.moon/) ([GitHub](https://github.com/damhiya)) for explaining continuation-passing style and the notion of continuations to me, and for providing feedback on my reconstruction of the definitions of the auxiliary type system. These discussions were helpful in deciphering the mathematical content of the Lean formalization.

## Reading guide

| English edition | How to read it |
| --- | --- |
| **Goucher-BM4-Upper-Outline** · [PDF](Goucher-BM4-Upper-Outline-EN.pdf) · [Markdown](Goucher-BM4-Upper-Outline-EN.md) | **Start with §1 for the proof.** Let $B$ be the generated BM4 matrices ordered by strict expansion, and assume $B$ is well-ordered. A $Z_2$-proof of the least-element principle for a recursive linear order $R$ compiles to a program. Its possible runs give a ranking of finite $R$-descending sequences and hence an embedding of $R$ into a bounded initial segment of $B$. Taking the supremum over such $R$ gives $\lvert Z_2\rvert_{\mathrm{WO}}\le\mathrm{otp}(B)$. |
| **Goucher-CPS-Rules** · [PDF](Goucher-CPS-Rules-EN.pdf) · [Markdown](Goucher-CPS-Rules-EN.md) | A reference for the continuation-passing style (CPS) type system. **Read PDF pages 1 and 7 together**, then return to page 2. The `record` rule for run-time values on page 1 uses `Param` and `Args`. The table on page 7 tells you which calls a value of each type accepts and which arguments each call takes. [§1 in Markdown](Goucher-CPS-Rules-EN.md#cps-01) · [§7 in Markdown](Goucher-CPS-Rules-EN.md#cps-07) |
| **BM4-Hydra** · [PDF](BM4-Hydra-EN.pdf) · [Markdown](BM4-Hydra-EN.md) | **Start here if BM4 is unfamiliar.** Sections 1–3 go from cutting a Kirby–Paris hydra to expanding a one-row matrix. If you already know the hydra game, §§5–6 give the general finite-row definition and work through a three-row expansion. |
| **Goucher-BM4-Weaker-Metatheory** · [PDF](Goucher-BM4-Weaker-Metatheory-EN.pdf) · [Markdown](Goucher-BM4-Weaker-Metatheory-EN.md) | Read this after the outline. It proposes to derive the upper bound in $\Pi^1_1\text{-}\mathsf{CA}_0$ assuming $\mathrm{WO}(B)$. Section 3 states the missing lemma. One must code execution histories by reals and prove that each legal reply yields a valid successor with a smaller matrix. Section 4 explains how the embedding would follow. |

## 한국어 안내

Adam P. Goucher는 AI의 도움을 받아 완전한 2차 산술 $Z_2$의 증명론적 서수가 BM4의 순서형과 같다는 증명을 Lean으로 작성했다. BM4는 Bashicu Matrix System(BMS)의 네 번째 판이다. 네 편의 해설은 $Z_2$의 증명론적 서수에 대한 상한을 어떻게 얻는지에 초점을 둔다. Lean 코드의 인용은 리비전 `fd800ec`를 기준으로 한다. [Goucher의 Lean 저장소][lean]

**네 편 모두 ChatGPT 6.2 Astra가 작성했다.** 나는 원래의 Lean 증명을 읽는 데 참고가 되도록 이 자료를 공개한다. 나 자신도 논증의 세부를 모두 이해한다고 장담할 수 없고, 원본 없이 이 해설만으로 논증을 따라갈 수 있는지도 확언하기 어렵다.

또한 continuation-passing style(CPS)과 continuation의 개념을 설명해 주고, 내가 재구성한 보조 타입 체계의 정의에 대해 의견을 주신 [문순원(Soonwon Moon)](https://sf.snu.ac.kr/soonwon.moon/) ([GitHub](https://github.com/damhiya)) 씨에게 감사드린다. 해당 논의는 Lean 형식화에 담긴 수학적 내용을 판독하는 데 도움이 되었다.


| 한국어판 | 읽는 방법 |
| --- | --- |
| **Goucher-BM4-Upper-Outline** · [PDF](Goucher-BM4-Upper-Outline-KO.pdf) · [Markdown](Goucher-BM4-Upper-Outline-KO.md) | **증명의 흐름을 보려면 이 문서의 1절부터 읽기를 권한다.** 생성된 BM4 행렬의 엄격한 전개 순서 $B$가 정렬이라고 가정한다. 재귀적 선형순서 $R$의 최소 원소 원리에 대한 $Z_2$-증명을 프로그램으로 번역한다. 가능한 실행들로부터 유한 $R$-하강열에 순위를 매기고, 이를 이용해 $R$을 $B$의 유계 시작구간에 매장한다. 이러한 $R$들의 순서형의 상한을 취하면 $\lvert Z_2\rvert_{\mathrm{WO}}\le\mathrm{otp}(B)$를 얻는다. |
| **Goucher-CPS-Rules** · [PDF](Goucher-CPS-Rules-KO.pdf) · [Markdown](Goucher-CPS-Rules-KO.md) | CPS(continuation-passing style) 타입 체계의 규칙을 정리한 문서다. **PDF 1쪽과 7쪽을 함께 읽은 뒤** 2쪽으로 돌아가기를 권한다. 실행 시의 값을 정의하는 1쪽의 `record` 규칙에는 `Param`과 `Args`가 나온다. 7쪽 표를 보면 각 타입의 값이 어떤 호출을 받을 수 있고 그때 어떤 인자를 받는지 알 수 있다. [Markdown 1절](Goucher-CPS-Rules-KO.md#cps-01) · [Markdown 7절](Goucher-CPS-Rules-KO.md#cps-07) |
| **BM4-Hydra** · [PDF](BM4-Hydra-KO.pdf) · [Markdown](BM4-Hydra-KO.md) | **BM4가 낯설다면 이 문서부터 읽기를 권한다.** 1–3절은 Kirby–Paris 히드라의 머리를 자르는 연산에서 한 행짜리 행렬의 전개 규칙을 이끌어 낸다. 히드라 게임에 이미 익숙하다면 5–6절에서 임의의 유한 행을 갖는 행렬의 정의와 세 행짜리 전개 예제를 바로 볼 수 있다. |
| **Goucher-BM4-Weaker-Metatheory** · [PDF](Goucher-BM4-Weaker-Metatheory-KO.pdf) · [Markdown](Goucher-BM4-Weaker-Metatheory-KO.md) | 상한 개요를 읽은 뒤 볼 제안서다. 목표는 $\Pi^1_1\text{-}\mathsf{CA}_0$에서 $\mathrm{WO}(B)$를 가정해 상한을 도출하는 것이다. 3절의 보조정리는 아직 증명해야 한다. 실행 이력을 실수로 부호화하고, 허용되는 각 응답에 대해 더 작은 행렬을 갖는 유효한 다음 상태를 얻을 수 있음을 보여야 한다. 4절은 이 보조정리로부터 순서 매장을 얻는 방법을 설명한다. |


## License

Copyright © 2026 Hanul Jeon.

Unless otherwise stated, all materials in this repository are licensed under the Creative Commons Attribution-NonCommercial 4.0 International License (CC BY-NC 4.0).

https://creativecommons.org/licenses/by-nc/4.0/

[lean]: https://github.com/apgoucher/z2_eq_bm4
