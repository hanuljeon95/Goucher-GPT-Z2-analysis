# 히드라에서 바시쿠 행렬까지

Kirby–Paris 게임의 오른쪽 끝 잎을 자르면 한 행짜리 수열 규칙이 보인다.
여기에 두 번째 부모 관계를 얹으면, 나무에서 서로 다른 두 질문을 할 수 있다.
어느 마디가 머리의 바로 아래에 있는가? 어디까지 거슬러 올라가야 복제할 부분 전체가 보이는가? 두 질문의 답이 달라지는 예를 따라가며 바시쿠 행렬 체계(Bashicu Matrix System, BMS)의 네 번째 판본인 **BM4**를 정의한다.

## 1. Kirby–Paris 히드라 게임

히드라는 뿌리 $\rho$를 가진 유한 나무다.
머리는 뿌리를 제외한 잎이다.
제 $n$수($n=1,2,\cdots$)에 헤라클레스가 머리 $H$를 하나 고른다.
$P$를 그 부모라고 하자.

- **$P=\rho$이면** $H$와 그 간선을 제거한다.
- **$P\ne\rho$이면** $H$와 그 간선을 제거한 뒤, $P$에 뿌리를 둔 **남은 부분나무 전체**의 복사본 $n$개를 $P$의 부모에게 붙인다. 원래의 $P$도 남으므로, 그 자리에는 같은 부분나무가 모두 $n+1$개 생긴다.

아래에서는 제2수에 $H$를 자른다.
$P$에 남은 자식 $U$까지 두 번 복제된다.

~~~mermaid
flowchart TB
  subgraph L["자르기 전"]
    direction TB
    r((ρ)) --- p((P))
    p --- u((U))
    p --- h((H))
  end
  subgraph R["자른 후"]
    direction TB
    s((ρ)) --- q((P))
    s --- q1((P′))
    s --- q2((P″))
    q --- v((U))
    q1 --- v1((U′))
    q2 --- v2((U″))
  end
~~~

**그림 1.** 복사본의 뿌리 $P'$와 $P''$는 $P$의 형제다.
자를 머리가 없어지고 $\rho$만 남으면 게임이 끝난다.

**왜 끝나는가.** 각 잎에는 $0$을 주고, 자식들의 값이 $\alpha_1\ge\cdots\ge\alpha_k$가 되도록 정렬한 뒤 부모에게 $\omega^{\alpha_1}+\cdots+\omega^{\alpha_k}$를 준다.
뿌리의 값은 $\varepsilon_0$ 미만이다.
머리를 잃은 $P$의 값이 $\gamma+1$에서 $\gamma$가 되면 조부모 자리의 항 $\omega^{\gamma+1}$ 하나가 $\omega^\gamma$의 유한 개 합으로 바뀐다.
따라서 조부모의 값이 줄고, 그 위의 조상과 뿌리의 값도 줄어든다.
그림 1에서는 $\omega^2$가 $\omega\cdot3$이 된다. Kirby와 Paris의 정리 2는 모든 전략이 승리하며, “모든 재귀적 전략이 승리한다”는 산술적 명제가 PA에서 증명되지 않음을 말한다. [Kirby–Paris, 정리 2][kp]

<!-- page -->

## 2. 히드라를 자연수 수열로 부호화하기

뿌리의 각 자식 아래에는 하나씩 부분나무가 있다.
뿌리 $\rho$를 잠시 지우면 이 부분나무들이 숲을 이룬다.
각 마디의 자식들에게 왼쪽에서 오른쪽 순서를 주고, 숲을 **전위순회**한다.
마디를 먼저 쓰고 그 자식들의 부분나무를 왼쪽부터 차례로 읽는다.
숲의 각 뿌리에는 깊이 $0$, 그 자식에게는 깊이 $1$을 준다.
이 깊이들을 적은 것이 수열이다.
빈 수열은 $\rho$ 하나만 있는 히드라다.

| 그림 1의 상태 | $\rho$를 제외한 전위순회 | 깊이 수열 |
|---|---|---|
| 자르기 전 | $P,U,H$ | $(0,1,1)$ |
| 제2수 직후 | $P,U,P',U',P'',U''$ | $(0,1,0,1,0,1)$ |

**수열에서 나무를 복원하는 법.** 자연수의 비어 있지 않은 수열 $(d_0,\cdots,d_{w-1})$이 어떤 순서 있는 숲의 깊이 수열일 필요충분조건은 $d_0=0$이고 언제나 $d_{i+1}\le d_i+1$인 것이다.
$d_i=0$이면 새 뿌리를 만든다.
$d_i>0$이면 왼쪽에서 가장 가까운 깊이 $d_i-1$의 마디에 $i$를 마지막 자식으로 붙인다.
전위순회 도중 한 번에 들어갈 수 있는 깊이는 한 단계이고, 끝낸 가지에서는 여러 단계 올라올 수 있기 때문이다.

~~~mermaid
flowchart TB
  r(("ρ")) --- p(("0 · P"))
  r --- q(("4 · Q"))
  p --- u(("1 · U"))
  p --- h(("3 · H"))
  u --- v(("2 · V"))
~~~

**그림 2.** 마디 이름 앞의 숫자는 전위순회 번호다.
깊이 수열은 $(0,1,2,1,0)$이다. 3번 마디 $H$의 바로 왼쪽에는 2번 $V$가 있지만, $H$의 부모는 깊이 $0$인 0번 $P$다. 4번 $Q$는 $\rho$에 직접 붙는다.

**게임에서 수열 규칙으로.** 원래 게임은 어느 머리든 고를 수 있다.
이제 그림의 평면 순서를 고정하고 **항상 가장 오른쪽 머리**를 고른다.
그러면 머리가 곧 수열의 마지막 항이다.
그 부모의 부분나무에서 머리만 뺀 나머지는 수열의 연속된 끝 구간이다.
이 관찰 때문에 절단과 재생을 ‘끝 항 하나를 지우고 끝 구간 하나를 되풀이하기’로 쓸 수 있다.
원래 게임에서는 $n$이 수를 둔 횟수였고, 아래의 전개 $A[n]$에서는 매번 $n\ge0$을 독립적으로 고른다. [Kirby–Paris][kp] · [Hunter, 정의 1.1][bm]

<!-- page -->

## 3. 한 행짜리 BMS — 원시 수열 체계 PrSS

**Primitive Sequence System**에서는 깊이 수열 $A=(d_0,\cdots,d_H)$의 맨 끝을 자른다.
$d_H=0$이면 끝 항만 지운다.
$d_H>0$이면 $d_b<d_H$인 가장 오른쪽 위치 $b<H$를 찾는다.
이 $b$가 머리의 부모다.
$G$를 $b$ 이전의 수열, $B=(d_b,\cdots,d_{H-1})$를 부모부터 머리 직전까지라 쓰면 전개는 다음과 같다.
병치는 이어붙이기이고, $B^{n+1}$은 $B$를 $n+1$번 이어 쓴 수열이다.

$$
A=G\,B\,(d_H)\qquad\Rightarrow\qquad A[n]=G\,B^{n+1}.
$$

그림 1에서 $A=(0,1,1)$, $b=0$, $B=(0,1)$이다.
따라서 $A[0]=(0,1)$, $A[1]=(0,1,0,1)$, $A[2]=(0,1,0,1,0,1)$이다.
맨 끝을 자르기 전에 있던 다른 잎이 블록의 마지막 $1$로 남는다. [Hunter, 정의 1.1과 서론][bm]

**실습 1. 원본과 복사본의 수.** koteitan의 yaBMS에서 `data`에 `(0)(1)(2)[2]`를 넣고 `expand`를 한 번 누른다.
괄호 한 쌍이 열 하나이며, `[2]`는 이번에 덧붙일 복사본의 개수다.
머리 $(2)$의 부모는 $(1)$이고 복제 구간에는 그 열 하나만 있다.
따라서 결과는 $(0)(1)(1)(1)$이다. 원본 $(1)$ 하나와 복사본 둘을 셀 수 있다. [yaBMS 계산기][yabms]

### 어떤 나무가 표준형인가

숲의 각 마디 $v$를 서수항 하나로 바꾸자. 자식이 왼쪽부터 $v_1,\cdots,v_k$이면 $t(v)=\omega^{t(v_1)+\cdots+t(v_k)}$로 두고, 잎에는 $t(v)=1$을 준다.
숲 전체는 각 뿌리 항을 왼쪽부터 더한 식이다.
제1절에서 잎의 값은 $0$이었고, 여기서 $t(v)$는 그 마디가 **부모의 합에 기여하는 항**이다.
정렬된 나무에서는 정확히 $t(v)=\omega^{\text{제1절에서 }v\text{의 값}}$이다.

**PrSS의 표준형 조건.** 모든 마디의 자식 항이 왼쪽부터 비증가하고, 숲의 뿌리 항들도 비증가해야 한다.
이는 모든 지수 안에서까지 칸토어 표준형(Cantor normal form)을 요구하는 조건이다.
거꾸로 $\varepsilon_0$ 미만의 칸토어 표준형을 받아서 각 항 $\omega^\alpha$를 뿌리 하나로, $\alpha$의 항들을 그 자식들로 바꾸면 원래의 표준 숲이 복원된다.
빈 숲까지 포함한 표준 PrSS의 순서형은 $\varepsilon_0$이다. [Hunter, 서론][bm]

| 수열 | 뿌리에서 읽은 식 | 표준성 |
|---|---|---|
| $(0,1,1)$ | $\omega^{1+1}=\omega^2$ | 표준 |
| $(0,1,0)$ | $\omega+1$ | 표준 |
| $(0,0,1)$ | $1+\omega$ | 비표준. 오른쪽 뿌리 항이 더 크다. |

마지막 수열도 제2절의 조건을 만족하므로 나무를 그릴 수 있다.
**그림이 존재하는 조건**과 **그 그림이 BMS의 표준 표기를 주는 조건**의 차이가 벌써 한 행에서 나타난다.
일반 BMS에서 ‘표준’의 공통 정의는 제5절에서 준다.

<!-- page -->

## 4. 두 번째 부모 관계 — 페어 수열 체계 PSS

**Pair Sequence System**의 열은 $c_i=(d_i,\ell_i)$이다.
첫 좌표로 순서 있는 숲을 그리고, 마디에 둘째 좌표 $\ell_i$를 라벨로 단다.
$p_0(i)$는 그 숲의 부모다.
**$p_1(i)$를 찾을 때는 $p_0(i)$에서 출발해 $0$-부모 길을 거슬러 올라가며, $\ell_j<\ell_i$를 처음 만족하는 조상 $j$를 고른다.** 그런 조상이 없으면 $p_1(i)$는 없다.
같은 라벨의 조상은 건너뛴다. [Hunter, 정의 1.1][bm]

$A=(0,0)(1,1)(2,1)$을 보자. 마지막 열 $H$의 보통 부모 $P=(1,1)$는 $H$와 라벨이 같다.
한 번 더 올라가면 $R=(0,0)$이 나온다.
따라서 $p_0(H)=P$이고 $p_1(H)=R$이다.

~~~mermaid
flowchart TB
  subgraph s0["0-parent"]
    direction BT
    v0n0(("R"))
    v0n1(("P"))
    v0n2(("H"))
    v0n1 --> v0n0
    v0n2 --> v0n1
  end
  subgraph s1["1-parent"]
    direction BT
    v1n0(("R"))
    v1n1(("P"))
    v1n2(("H"))
    v1n1 --> v1n0
    v1n2 --> v1n0
  end
  s0 ~~~ s1
  classDef cut fill:#FBE9DF,stroke:#9C482B,color:#682D16
  class v0n2,v1n2 cut
~~~

**그림 3.** 같은 세 마디의 두 부모 관계. 이 그림부터 $x$에서 $y$로 향하는 화살표는 $y$가 $x$의 직접 부모라는 뜻이다.
$H$에서 출발하면 $0$-부모는 $P$, $1$-부모는 $R$이다.

**$A[1]$은 어떻게 자라는가.** 머리에 $1$-부모가 있으므로 $b=R$에서 시작하는 블록 $(0,0)(1,1)$을 택한다.
원본을 두고 한 벌 더 붙인다.
새 블록의 뿌리가 잘린 $H$의 자리인 깊이 $2$에 오도록 **블록 전체의 깊이를 $2$만큼 더하고 라벨은 보존**한다.

$$
A[1]=\underbrace{(0,0)(1,1)}_{\text{원본}}\ \underbrace{(2,0)(3,1)}_{\text{복사본}}.
$$

복사본 내부에서 $(3,1)$은 이전처럼 자기 블록의 뿌리 $(2,0)$의 자식이다.
복사본의 뿌리 $(2,0)$의 보통 부모는 원래 $H$가 붙어 있던 $P=(1,1)$이다.
$R',P'$를 새 블록의 두 마디라고 쓰면, 전개 후의 직접 부모 간선은 $R\xleftarrow{0,1}P\xleftarrow{0}R'\xleftarrow{0,1}P'$이다.
같은 자리의 머리를 $(2,0)$으로 바꾼 입력 $(0,0)(1,1)(2,0)$에서는 $1$-부모가 없다.
보통 부모 $P$에서 시작하여, $[1]$의 결과는 **형제** 둘을 가진 $(0,0)(1,1)(1,1)$이다.

**실습 2. 복제 구간 고르기.** `(0,0)(1,1)(2,2)(3,2)[2]`에서 머리의 $0$-부모는 $(2,2)$다.
둘째 좌표가 같으므로 $1$-부모는 한 단계 위의 $(1,1)$이다. 블록 $(1,1)(2,2)$의 첫째 행에 복사할 때마다 $3-1=2$씩 더한다. [Fish의 BM4 계산기][fish]

$$
A[2]=(0,0)\mid(1,1)(2,2)\mid(3,1)(4,2)\mid(5,1)(6,2).
$$

**라벨도 표준성을 제한한다.** 라벨이 $0,1,1$인 첫 가지는 표준이다.
세 행짜리 시작 행렬의 $[2]$가 주는 $(0,0)(1,1)(2,2)$에서 $[1]$을 취하면 얻는다.
같은 모양에 $0,0,1$을 붙인 $(0,0)(1,0)(2,1)$은 비표준이다.
이것이 표준이라면 사전식으로 더 큰 $(0,0)(1,1)$에서 전개해 도달해야 한다.
그런데 그 행렬을 한 번 전개하면 둘째 행이 전부 $0$이 되고, 이후 전개에서도 그 행은 계속 $0$이다. PSS의 표준형은 Buchholz의 표기체계에서 $D_0D_\omega 0$ 미만의 항들과 순서동형이다. [Hunter, 따름정리 2.4][bm] · [P進大好きbot의 증명][pss] · [Naruyoko의 대응 정리][trans]

<!-- page -->

## 5. 임의의 유한 행을 갖는 BMS

높이 $h$, 너비 $w$인 배열을 $A=(c_0,\cdots,c_{w-1})$라 하고, $c_i=(a_{0,i},\cdots,a_{h-1,i})$로 쓴다.
**열 하나가 마디 하나**이고, 행 $r$은 그 마디들 위의 $r$-부모 관계를 정한다.
행 번호와 열 번호는 모두 $0$에서 시작한다.
$j\prec_r i$는 $i$에서 $p_r$를 한 번 이상 따라가면 $j$에 이른다는 뜻이다.

1. $p_0(i)$는 $j<i$이고 $a_{0,j}<a_{0,i}$인 가장 큰 $j$다.
2. $r>0$일 때 $p_r(i)$는 $j\prec_{r-1} i$이고 $a_{r,j}<a_{r,i}$인 가장 큰 $j$다.
3. 후보가 없으면 그 부모는 정의되지 않는다. 한 단계 높은 조상은 한 단계 낮은 조상이기도 하다. 즉 $j\prec_r i$이면 $j\prec_{r-1} i$이다. [Hunter, 정의 1.1][bm]

예컨대 $c_0=(0,0,0)$, $c_1=(1,1,1)$, $c_2=(2,2,1)$, $H=c_3=(3,2,1)$이라 하자. 하나의 머리에 세 부모가 있고 **셋 다 다른 마디**다.

| 머리 $H$에서 찾을 관계 | 가까운 순서로 검사하는 후보 | 선택 |
|---|---|---|
| $0$-부모 | 왼쪽 열 중 $c_2$에서 $2<3$ | $c_2$ |
| $1$-부모 | $0$-조상 $c_2,c_1,c_0$의 둘째 좌표 $2,1,0$ | $c_1$ |
| $2$-부모 | $1$-조상 $c_1,c_0$의 셋째 좌표 $1,0$ | $c_0$ |

### 표준 행렬과 그 순서

$\mathbf{k}_h$를 성분이 모두 $k$인 길이 $h$의 열이라 하고 $S_h=(\mathbf{0}_h)(\mathbf{1}_h)$라 두자. **BM4의 표준 행렬 전체**는 모든 $S_h$를 포함하고 전개 $A\mapsto A[n]$에 닫힌 최소의 집합이다.
따라서 표준 행렬에는 어느 시작 행렬에서 출발하는 유한한 전개 이력이 있다.
‘2-BMS’는 높이 두 행 이하인 부분을, ‘BM4’의 4는 판본 번호를 가리킨다.
아래쪽에 덧붙인 영 행은 생략하며, 이때 열의 개수는 보존한다. [Hunter, 정의 1.1][bm]

$h$행 부분 전체를 얻으려면 임의 길이의 대각선 가지 $(\mathbf{0}_h)(\mathbf{1}_h)\cdots(\mathbf{m}_h)$에서 출발할 수 있다.
이 가지는 $S_{h+1}[m]$이다.
가령 $(0,1,2,3)$은 일행 표준 수열이고 $S_2[3]$에서 얻어진다.
$S_1=(0,1)$ 하나에서 시작하면 이 수열에는 이르지 못한다. [Hunter, 정의 1.1][bm] · [고정 행 수에서의 정의][porbms]

표준 행렬들에 $A[n]\le A$를 생성 관계로 주면, 이 순서는 **열을 왼쪽부터 사전식으로, 한 열 안에서는 행 $0$부터 사전식으로 비교**하는 순서와 일치한다.
접두부는 이를 제대로 연장한 배열보다 작다.
$A[0]$이 마지막 열의 삭제이므로 표준 행렬의 모든 접두부도 표준이다.
또한 $S_{h+1}[1]=S_h$이고 모든 표준 행렬은 어느 $S_h$ 이하이므로, 행 수를 늘리며 얻는 $(S_h)_{h<\omega}$는 BM4 전체에서 공종이다. [Hunter, 보조정리 2.3과 따름정리 2.4][bm]

<!-- page -->

## 6. BM4의 정확한 전개 규칙

**① 원래 행렬에서 복제할 구간을 고른다.** 전개 매개변수 $n\ge0$을 고정한다. 높이가 $h$이고 열이 $w>0$개인 행렬 $A$에서 오른쪽 끝 열 $c_H$가 머리다. 여기서 $H=w-1$이다.
어느 행에도 머리의 부모가 없으면 $c_H$만 지운다. 부모가 있으면 $p_r(H)$가 정의되는 가장 큰 행 번호를 $t$라 하고, 그 부모의 열 번호를 $b=p_t(H)$라 하자.
행렬 위에서 **복제가 시작되는 열** $R=c_b$와 **잘라 낼 열** $c_H$를 표시한다.

$$
A=\left[ \underbrace{\begin{matrix}a_{0,0}&\cdots&a_{0,b-1}\\ \vdots&&\vdots\\ a_{h-1,0}&\cdots&a_{h-1,b-1}\end{matrix}}_{G} \;\middle|\; \underbrace{\begin{matrix}u_0&x_{0,1}&\cdots&x_{0,q}\\ \vdots&\vdots&&\vdots\\ u_{h-1}&x_{h-1,1}&\cdots&x_{h-1,q}\end{matrix}}_{B_0=(R,\,X_1,\,\cdots,\,X_q)} \;\middle|\; \underbrace{\begin{matrix}v_0\\ \vdots\\ v_{h-1}\end{matrix}}_{c_H} \right].
$$

왼쪽 $G$에는 $R$보다 앞선 열들이 온다. 가운데 $B_0$에는 $R$부터 머리 직전까지의 **모든 열**이 온다.
$R$ 뒤의 열을 차례로 $X_j=c_{b+j}$라 썼으며 $q=H-b-1$이다. $R$이 첫 열이면 $G$가 비고, $R$ 바로 다음이 머리이면 $B_0$에는 $R$ 하나만 있다.
$R$의 $r$행 값은 $u_r$, $X_j$의 값은 $x_{r,j}$, 머리의 값은 $v_r$이다.

**② 각 칸의 증가량을 정한다.** 절단 행 $t$보다 위에 있는 행 $r<t$를 가로로 읽자. 먼저 그 행의 머리 값 $v_r$에서 시작 열의 값 $u_r$를 빼서 **얼마나** 올릴지 정한다. 이 차이가 $\Delta_r=v_r-u_r$다.
$R$은 머리의 $r$-조상이므로 $\Delta_r>0$이다.

이제 같은 행에서 **어느 칸에** $\Delta_r$를 더할지 정한다. $R$ 자신의 칸에는 항상 더한다.
$X_j$의 칸은 원래 행렬에서 $X_j$의 $r$-부모를 따라 $R$에 도달할 때만 더한다. 도달하면 $e_{r,j}=1$, 그 밖에는 $e_{r,j}=0$으로 표시한다. 제5절의 기호로 $e_{r,j}=1$일 조건은 $b\prec_r b+j$다.
이렇게 얻은 $B_0$ 한 벌의 증가량을 행렬 $D$에 적으면 다음과 같다. 첫째 줄과 마지막 줄은 표시된 범위의 각 행을 대표한다.

$$
\begin{array}{c|cccc} D & R & X_1 & \cdots & X_q\\ \hline 0\le r<t & \Delta_r & e_{r,1}\Delta_r & \cdots & e_{r,q}\Delta_r\\ \hline r=t & 0 & 0 & \cdots & 0\\ t<r<h & 0 & 0 & \cdots & 0 \end{array}
$$

따라서 $D$에서 절단 행 $t$와 그 아래는 전부 $0$이다. 그 위에서는 같은 행의 두 칸도 $r$-부모 사슬에 따라 서로 다른 증가량을 받을 수 있다. [Hunter, 정의 1.1][bm] · [BM4 구현][code]

<!-- page -->

### 첫 복사본과 그다음 복사본

**③ 머리를 자르고 오른쪽에 복사본을 붙인다.** 접두부 $G$의 $r$행 전체를 $g_r=(a_{r,0},\cdots,a_{r,b-1})$로 묶어 쓰자. 한 벌을 붙인 $A[1]$은 다음 행렬이다. 위에서부터 $r<t$인 각 행, 절단 행 $t$, $s>t$인 각 행을 적었다. 범위가 비면 해당 줄은 생략한다. 두 세로선은 $G$, 원본 $B_0$, 첫 복사본 $B_1$의 경계다.

$$
A[1]=\left[ \begin{array}{c|cccc|cccc} g_r&u_r&x_{r,1}&\cdots&x_{r,q}&v_r&x_{r,1}+e_{r,1}\Delta_r&\cdots&x_{r,q}+e_{r,q}\Delta_r\\ \hline g_t&u_t&x_{t,1}&\cdots&x_{t,q}&u_t&x_{t,1}&\cdots&x_{t,q}\\ g_s&u_s&x_{s,1}&\cdots&x_{s,q}&u_s&x_{s,1}&\cdots&x_{s,q} \end{array}\right].
$$

**절단 자리에 온 열부터 읽어 보자.** 두 번째 세로선 바로 오른쪽이 $R$의 첫 복사본 $R^{(1)}$이다. $r<t$에서는 $u_r+\Delta_r=v_r$이고, $r\ge t$에서는 $u_r$가 그대로 복사된다.
그러므로 $R^{(1)}=(v_0,\cdots,v_{t-1},u_t,\cdots,u_{h-1})^{\mathsf T}$이다. $r$-부모는 그 열의 $0$행부터 $r$행까지의 값과 왼쪽 열들로 결정된다. $r<t$이면 이 자료가 옛 머리와 일치하므로 $R^{(1)}$은 옛 머리와 같은 $r$-부모를 갖는다.
같은 복사본 안에서 $e_{r,j}=0$인 칸도 함께 복사되며 그 값은 $x_{r,j}$이다.

**$k$번째 복사본 읽기.** $1\le k\le n$이라 하자. 증가할 칸의 표시 $e_{r,j}$와 상승폭 $\Delta_r$는 원본에서 한 번 정한다. 같은 칸을 $k$번째 복사본에서 읽으면 다음과 같다.

$$
B_k=B_0+kD=\left[ \begin{array}{cccc} u_r+k\Delta_r&x_{r,1}+k e_{r,1}\Delta_r&\cdots&x_{r,q}+k e_{r,q}\Delta_r\\ \hline u_t&x_{t,1}&\cdots&x_{t,q}\\ u_s&x_{s,1}&\cdots&x_{s,q} \end{array}\right].
$$

두 벌을 붙이면 머리를 한 번 자른 자리에 $B_1=B_0+D$와 $B_2=B_0+2D$가 차례로 온다. 일반적으로는 다음 순서로 이어 붙인다.

$$
A[n]=\bigl[\,G\mid B_0\mid B_1\mid\cdots\mid B_n\,\bigr]\quad(n\ge1).
$$

**경계 경우.** $n=0$이면 머리만 지워 $G\,B_0$가 남는다. $t=0$이면 $D=0$이므로 원본 $B_0$ 뒤에 똑같은 블록을 $n$벌 붙인다.
두 행인 PSS에서 $t=1$이면 $R$에서 시작하는 블록 전체가 $0$-부모 부분나무에 속해 첫 행이 통째로 이동한다.
빈 행렬은 $\varnothing[n]=\varnothing$이다.
전개가 끝나면 맨 아래에서부터 연속한 영 행을 생략하되 열의 개수는 보존한다.

**사전식 감소.** $n>0$이고 $t$가 존재하면 머리와 $R^{(1)}$이 처음 달라지는 행은 정확히 $t$다.
$b=p_t(H)$이므로 $u_t<v_t$이고, 그 앞의 행들은 일치한다. 따라서 $A[n]$은 $A$보다 사전식으로 작아진다. 표준 행렬에서 이 순서가 정렬이라는 사실은 제7절에서 설명한다. [Hunter, 보조정리 2.1, 정리 2.7][bm]

실습 3에서는 $(R,X_1,X_2,X_3)=(a,b,c,d)$이다. 가운데 행의 표시는 $(1,1,0,0)$이므로 첫 복사본에서는 $a,b$의 가운데 값에 $1$을, 둘째 복사본에서는 같은 자리에 $2$를 더한다.

<!-- page -->

### 세 행에서 직접 계산해 보기

Fish의 계산기에서는 `Initial variable`에 행렬과 `[n]`을 함께 넣는다. `Version 4`와 `(1) Constant`를 고른 뒤 `Detailed output`을 켜고 `Go`를 누르면 복제 구간 `B`와 상승폭 `Delta`를 확인할 수 있다. [Fish의 BM4 계산기][fish]

다음 표준 행렬에서 $R,U,V,H$는 각각 열 번호 $0,1,2,3$이다.
$H$와 $U$는 값이 같은 서로 다른 마디다.

$$
A=\underbrace{(0,0,0)}_R\ \underbrace{(1,1,1)}_U\ \underbrace{(2,0,0)}_V\ \underbrace{(1,1,1)}_H.
$$

~~~mermaid
flowchart TB
  subgraph s0["0-parent"]
    direction BT
    v0n0(("R"))
    v0n1(("U"))
    v0n2(("V"))
    v0n3(("H"))
    v0n1 --> v0n0
    v0n2 --> v0n1
    v0n3 --> v0n0
  end
  subgraph s1["1-parent"]
    direction BT
    v1n0(("R"))
    v1n1(("U"))
    v1n2(("V"))
    v1n3(("H"))
    v1n1 --> v1n0
    v1n3 --> v1n0
  end
  subgraph s2["2-parent"]
    direction BT
    v2n0(("R"))
    v2n1(("U"))
    v2n2(("V"))
    v2n3(("H"))
    v2n1 --> v2n0
    v2n3 --> v2n0
  end
  s0 ~~~ s1 ~~~ s2
  classDef cut fill:#FBE9DF,stroke:#9C482B,color:#682D16
  class v0n3,v1n3,v2n3 cut
~~~

**그림 4.** 같은 네 마디를 $0$-, $1$-, $2$-부모 관계별로 나누어 그렸다. 홀로 놓인 마디도 그 행의 뿌리다.
$V$의 $1$행 값은 $0$이므로 $1$-부모가 없다.
$V$는 $R$의 $0$-자손이고, $R$의 $1$-자손에서는 빠진다.

$H$에서는 $p_0(H)=p_1(H)=p_2(H)=R$이다.
따라서 $t=2$, $b=0$, $B_0=(R,U,V)$이고 $\Delta_0=\Delta_1=1$이다.
$V$도 복사할 세 열 중 하나지만, 그 둘째 좌표에는 표시가 붙지 않는다.

| $B_0$의 열 | 상승하는 행 | $B_1$의 대응 열 | $B_2$의 대응 열 |
|---|---|---|---|
| $R=(0,0,0)$ | $0,1$ (블록의 첫 열) | $(1,1,0)$ | $(2,2,0)$ |
| $U=(1,1,1)$ | $0,1$ | $(2,2,1)$ | $(3,3,1)$ |
| $V=(2,0,0)$ | $0$ | $(3,0,0)$ | $(4,0,0)$ |

$A[1]$은 $B_0B_1$이므로 $(0,0,0)(1,1,1)(2,0,0)(1,1,0)(2,2,1)(3,0,0)$이다.
$A[2]$에는 표의 마지막 열에 적은 세 열을 순서대로 한 번 더 붙인다.

**어디에 붙었는가.** $B_1$의 세 마디를 $R',U',V'$라 하자. $0$-부모는 $p_0(R')=R$, $p_0(U')=R'$, $p_0(V')=U'$이다.
$R'$은 보통 나무에서 잘린 $H$의 자리에 붙었고, 복사본 안의 두 간선은 원본과 같다.
$1$행에서는 $p_1(R')=R$, $p_1(U')=R'$이고 $V'$는 여전히 $1$-부모가 없다.
$2$행에서는 $R'$의 라벨이 $0$이라서 $p_2(R')$가 없다.
**복제되는 구간**은 한 번 정하지만, **복사본과 앞 블록의 연결**은 행마다 다시 읽어야 한다. [Hunter, 보조정리 2.5][bm]

<!-- page -->

### 실습 3. 다섯 열에서 복사할 칸 찾기

앞 예제의 $R,U,V,H$를 $a,b,c,h$로 바꾸고, $c$와 머리 $h$ 사이에 $d=(3,1,0)$을 넣자.
이 예제에서 $h$는 맨 끝 마디의 이름이다. $b$와 $h$는 좌표가 같아도 서로 다른 마디다.

$$
M=\begin{array}{c|ccccc}
 &a&b&c&d&h\\ \hline
0\text{행}&0&1&2&3&1\\
1\text{행}&0&1&0&1&1\\
2\text{행}&0&1&0&0&1
\end{array}
$$

**복제할 구간.** $h$의 첫 좌표는 $1$이다. 왼쪽으로 $d,c,b,a$의 값 $3,2,1,0$을 살피면 처음 더 작은 값은 $a$에서 나온다.
따라서 $p_0(h)=a$이다. $a$는 둘째 좌표와 셋째 좌표에서도 $h$보다 작아서 $p_1(h)=p_2(h)=a$이다.
절단에 쓰이는 행은 $t=2$이다. $a$부터 $h$ 직전까지 네 열이 모두 $B_0=(a,b,c,d)$가 된다.

**증가할 칸.** $0$행과 $1$행의 상승폭은 모두 $1-0=1$이다. $0$-부모 사슬 $d\to c\to b\to a$에서는 네 마디 모두 $a$에 도달한다.
$1$-부모 관계에는 $b\to a$와 $d\to c$라는 두 사슬이 있다. $c$의 가운데 값은 $0$이어서 그 자리에서 사슬이 끝난다.
따라서 가운데 행은 $a,b$에서만 증가한다. $2$행은 절단에 쓰였으므로 상승하는 칸이 없다.

$$
B_0=\begin{pmatrix}0&1&2&3\\0&1&0&1\\0&1&0&0\end{pmatrix},\qquad
D=\begin{pmatrix}1&1&1&1\\1&1&0&0\\0&0&0&0\end{pmatrix}.
$$

**한 벌과 두 벌의 결과.** 세로선 사이 한 구간이 한 블록이다. $M[1]$은 $B_0$ 오른쪽에 $B_0+D$를 붙인다.
$M[2]$에서는 같은 머리 $h$를 자르고 $B_0+D$와 $B_0+2D$를 차례로 붙인다. 둘째 전개를 따로 하는 $M[1][1]$에서는 새 머리 $d'$를 자르게 된다.

$$
M[1]=\left(\begin{array}{cccc|cccc}
0&1&2&3&1&2&3&4\\
0&1&0&1&1&2&0&1\\
0&1&0&0&0&1&0&0
\end{array}\right),\qquad
M[2]=\left(\begin{array}{cccc|cccc|cccc}
0&1&2&3&1&2&3&4&2&3&4&5\\
0&1&0&1&1&2&0&1&2&3&0&1\\
0&1&0&0&0&1&0&0&0&1&0&0
\end{array}\right).
$$

**계산기 입력.** 아래 두 줄을 각각 실행하면 같은 $M$의 두 전개를 비교할 수 있다. [yaBMS][yabms] · [Fish의 계산기][fish]

- 한 벌 $M[1]$　`(0,0,0)(1,1,1)(2,0,0)(3,1,0)(1,1,1)[1]`
- 두 벌 $M[2]$　`(0,0,0)(1,1,1)(2,0,0)(3,1,0)(1,1,1)[2]`

Fish의 상세 출력에서 `Delta`는 행별 상승폭이고 `C`는 그 상승폭을 적용할 칸의 표시다. 둘을 칸마다 곱하면 위의 $D$가 나온다.

<!-- page -->

### 실습 3의 0-부모 숲

그림 5–7은 같은 세 상태를 보여 준다. $M$은 절단 전이고, $M[1]$과 $M[2]$는 각각 한 벌과 두 벌을 붙인 직후다.
$a',b',c',d'$는 첫 복사본, $a'',b'',c'',d''$는 둘째 복사본의 마디다. 각 그림에서 화살표는 자식에서 그 행의 직접 부모를 가리킨다.

~~~mermaid
flowchart TB
  subgraph s0["M"]
    direction BT
    v0n0(("a"))
    v0n1(("b"))
    v0n2(("c"))
    v0n3(("d"))
    v0n4(("h"))
    v0n1 --> v0n0
    v0n2 --> v0n1
    v0n3 --> v0n2
    v0n4 --> v0n0
  end
  subgraph s1["M[1]"]
    direction BT
    v1n0(("a"))
    v1n1(("b"))
    v1n2(("c"))
    v1n3(("d"))
    v1n4(("a′"))
    v1n5(("b′"))
    v1n6(("c′"))
    v1n7(("d′"))
    v1n1 --> v1n0
    v1n2 --> v1n1
    v1n3 --> v1n2
    v1n4 --> v1n0
    v1n5 --> v1n4
    v1n6 --> v1n5
    v1n7 --> v1n6
  end
  subgraph s2["M[2]"]
    direction BT
    v2n0(("a"))
    v2n1(("b"))
    v2n2(("c"))
    v2n3(("d"))
    v2n4(("a′"))
    v2n5(("b′"))
    v2n6(("c′"))
    v2n7(("d′"))
    v2n8(("a″"))
    v2n9(("b″"))
    v2n10(("c″"))
    v2n11(("d″"))
    v2n1 --> v2n0
    v2n2 --> v2n1
    v2n3 --> v2n2
    v2n4 --> v2n0
    v2n5 --> v2n4
    v2n6 --> v2n5
    v2n7 --> v2n6
    v2n8 --> v2n4
    v2n9 --> v2n8
    v2n10 --> v2n9
    v2n11 --> v2n10
  end
  s0 ~~~ s1 ~~~ s2
  classDef cut fill:#FBE9DF,stroke:#9C482B,color:#682D16
  class v0n4 cut
  classDef one fill:#E2F2EA,stroke:#26715C,color:#174B3E
  class v1n4,v1n5,v1n6,v1n7,v2n4,v2n5,v2n6,v2n7 one
  classDef two fill:#E7EDF9,stroke:#516D9F,color:#2B4474
  class v2n8,v2n9,v2n10,v2n11 two
~~~

**그림 5.** $0$-부모. $M$에서는 $h$가 $a$에 붙어 있다. $M[1]$에서는 $a'$가 그 자리에 붙고, $M[2]$에서는 $a''$가 $a'$에 붙어 새 가지를 낸다.

**첫 복사본이 $h$의 자리를 이어받는 이유.** 첫 열 $a$ 자신은 모든 $r<t$에서 상승 조건을 만족한다.
따라서 첫 복사본의 좌표는 $a'_r=a_r+(h_r-a_r)=h_r$이다. $a'$ 왼쪽의 열들도 절단 전 $h$ 왼쪽의 열들과 같다.
첫 좌표가 같으므로 $0$-부모가 같고, 같은 $0$-부모 사슬에서 같은 둘째 좌표를 비교하므로 $1$-부모도 같다.
일반적으로 이 귀납은 $r<t$인 각 행에 적용된다. 이 예에서는 $p_0(a')=p_0(h)=a$이고 $p_1(a')=p_1(h)=a$이다. [Hunter, 정의 1.1과 보조정리 2.5][bm]

**둘째 복사본이 붙는 곳.** $a''$의 첫 좌표는 $2$다. 바로 왼쪽의 $d',c',b',a'$를 차례로 보면 첫 좌표가 $4,3,2,1$이므로 $p_0(a'')=a'$이다.
따라서 가장 긴 사슬은 $d''\to c''\to b''\to a''\to a'\to a$이고, 간선 다섯 개를 지난다.
이 예에서 $k$번째 블록의 첫 좌표들은 $k,k+1,k+2,k+3$이다. 블록을 한 벌 더 붙일 때마다 첫 마디가 직전 블록의 첫 마디에 붙으므로 $M[n]$의 최대 $0$-깊이는 $n+3$이다.

<!-- page -->

### 실습 3의 1-부모 숲과 2-부모 숲

~~~mermaid
flowchart TB
  subgraph s0["M"]
    direction BT
    v0n0(("a"))
    v0n1(("b"))
    v0n2(("c"))
    v0n3(("d"))
    v0n4(("h"))
    v0n1 --> v0n0
    v0n3 --> v0n2
    v0n4 --> v0n0
  end
  subgraph s1["M[1]"]
    direction BT
    v1n0(("a"))
    v1n1(("b"))
    v1n2(("c"))
    v1n3(("d"))
    v1n4(("a′"))
    v1n5(("b′"))
    v1n6(("c′"))
    v1n7(("d′"))
    v1n1 --> v1n0
    v1n3 --> v1n2
    v1n4 --> v1n0
    v1n5 --> v1n4
    v1n7 --> v1n6
  end
  subgraph s2["M[2]"]
    direction BT
    v2n0(("a"))
    v2n1(("b"))
    v2n2(("c"))
    v2n3(("d"))
    v2n4(("a′"))
    v2n5(("b′"))
    v2n6(("c′"))
    v2n7(("d′"))
    v2n8(("a″"))
    v2n9(("b″"))
    v2n10(("c″"))
    v2n11(("d″"))
    v2n1 --> v2n0
    v2n3 --> v2n2
    v2n4 --> v2n0
    v2n5 --> v2n4
    v2n7 --> v2n6
    v2n8 --> v2n4
    v2n9 --> v2n8
    v2n11 --> v2n10
  end
  s0 ~~~ s1 ~~~ s2
  classDef cut fill:#FBE9DF,stroke:#9C482B,color:#682D16
  class v0n4 cut
  classDef one fill:#E2F2EA,stroke:#26715C,color:#174B3E
  class v1n4,v1n5,v1n6,v1n7,v2n4,v2n5,v2n6,v2n7 one
  classDef two fill:#E7EDF9,stroke:#516D9F,color:#2B4474
  class v2n8,v2n9,v2n10,v2n11 two
~~~

**그림 6.** $1$-부모. 절단 전 $b$와 $d$의 깊이는 모두 $1$이다. 한 벌을 붙이면 $b'\to a'\to a$의 깊이는 $2$, $d'\to c'$의 깊이는 $1$이다.
두 벌을 붙이면 $b''\to a''\to a'\to a$의 깊이는 $3$, $d''\to c''$의 깊이는 여전히 $1$이다. $c,c',c''$는 각자 자기 나무의 뿌리다.

~~~mermaid
flowchart TB
  subgraph s0["M"]
    direction BT
    v0n0(("a"))
    v0n1(("b"))
    v0n2(("c"))
    v0n3(("d"))
    v0n4(("h"))
    v0n1 --> v0n0
    v0n4 --> v0n0
    v0n2 ~~~ v0n3
  end
  subgraph s1["M[1]"]
    direction BT
    v1n0(("a"))
    v1n1(("b"))
    v1n2(("c"))
    v1n3(("d"))
    v1n4(("a′"))
    v1n5(("b′"))
    v1n6(("c′"))
    v1n7(("d′"))
    v1n1 --> v1n0
    v1n5 --> v1n4
    v1n2 ~~~ v1n3
    v1n6 ~~~ v1n7
  end
  subgraph s2["M[2]"]
    direction BT
    v2n0(("a"))
    v2n1(("b"))
    v2n2(("c"))
    v2n3(("d"))
    v2n4(("a′"))
    v2n5(("b′"))
    v2n6(("c′"))
    v2n7(("d′"))
    v2n8(("a″"))
    v2n9(("b″"))
    v2n10(("c″"))
    v2n11(("d″"))
    v2n1 --> v2n0
    v2n5 --> v2n4
    v2n9 --> v2n8
    v2n2 ~~~ v2n3
    v2n6 ~~~ v2n7
    v2n10 ~~~ v2n11
  end
  s0 ~~~ s1 ~~~ s2
  classDef cut fill:#FBE9DF,stroke:#9C482B,color:#682D16
  class v0n4 cut
  classDef one fill:#E2F2EA,stroke:#26715C,color:#174B3E
  class v1n4,v1n5,v1n6,v1n7,v2n4,v2n5,v2n6,v2n7 one
  classDef two fill:#E7EDF9,stroke:#516D9F,color:#2B4474
  class v2n8,v2n9,v2n10,v2n11 two
~~~

**그림 7.** $2$-부모. 전개 후 각 블록 안에는 $b\to a$에 대응하는 간선 하나가 있고, $c,d$에 대응하는 마디들은 각각 고립점이다. 따라서 블록마다 독립된 숲이 생긴다.

**절단에 쓰인 행에서의 부모.** $a'$의 $2$행 값은 원본 $a$의 값인 $0$이다. 그래서 $a'$는 이 행에서 새 뿌리가 된다. 일반적으로 복제 시작 마디 $R=p_t(h)$에 $t$-부모 $q$가 있으면 첫 복사본 $R'$도 $q$에 붙어 $R$의 형제가 된다.
실제로 $t$-부모를 찾을 때 $R$에 닿기 전의 후보들은 모두 옛 머리의 $t$행 값 이상이다. $R'$의 $t$행 값은 $R$과 같으므로 $R$까지 건너뛰고, 이후 $R$의 부모를 정했던 같은 후보들을 검사한다. [Hunter, 정의 1.1][bm]

같은 마디 $d''$에서 세 그림의 뿌리까지 가는 거리를 차례로 읽으면 $5,1,0$이다. 이것이 $M[2]$의 마지막 열 $(5,1,0)$이다.

<!-- page -->

## 7. Patterns of resemblance와 stability

열의 번호를 왼쪽부터 일렬로 놓고 행별 조상 관계를 화살표로 그리면, 행렬 하나는 유한한 관계구조 $(\{0,\cdots,w-1\},<,\prec_0,\cdots,\prec_{h-1})$를 준다.
제6절 그림에서 $j$가 부모 $i$를 가리키면 조상 관계에서는 $i\prec_r j$라고 쓴다. 즉 순서쌍에는 조상이 먼저 온다.
전개가 정초적임을 보이는 한 방법은 각 열에 실제 서수 $f(i)$를 배정하고, 화살표 하나하나를 서수 사이의 초등성으로 실현하는 것이다.
두 해석에서 **어떤 구조의 초등성**을 쓰는지가 중요하다.

### Carlson의 PoR에서 유한한 그림이 뜻하는 것

Carlson의 1차 *patterns of resemblance*에서는 서수의 순서와 덧셈의 그래프에 관계 $\le_1^{\mathrm C}$를 추가한 구조 $\mathcal R_1$을 쓴다.
이 관계 자체를 포함하는 언어에서 다음 조건이 성립하도록 서수 초기구간에 따라 귀납적으로 정의한다.

$$
\alpha\le_1^{\mathrm C}\beta\quad\Longleftrightarrow\quad \mathcal R_1\!\upharpoonright\!\alpha\ \preceq_{\Sigma_1}\ \mathcal R_1\!\upharpoonright\!\beta.
$$

유한한 부분구조에서, 작은 쪽의 유한 매개변수 $X$를 고정하면 큰 쪽에서 실현되는 유한 관계도표를 존재명제로 쓸 수 있다.
$\Sigma_1$-초등성은 같은 도표의 증인들을 작은 쪽에서도 찾게 해 준다. 2차 PoR에서는 $\le_1^{\mathrm C},\le_2^{\mathrm C}$를 함께 넣은 언어에서 각 초기구간 사이의 $\Sigma_1$-, $\Sigma_2$-초등성을 읽는다. BM4를 직접 다루는 koteitan의 해석은 순서와 $h$개의 초등부분구조 관계만 둔 순수 구조 $(\mathrm{Ord},\le,\le_1,\cdots,\le_h)$를 쓴다.
여기서 행 $r$의 조상 화살표를 실현하는 관계는 $<_{r+1}$이다. [Carlson, 1차 PoR][carlson1] · [Carlson, 2차 PoR][carlson2] · [유한 행 BM4의 PoR 해석][porbms]

### 구성가능 위계에서의 안정적 실현

Hunter가 택한 구조는 $(L_\alpha,\in)$이다.
약자 $\alpha\triangleleft_r\beta$를 $\alpha<\beta$이고 $L_\alpha\prec_{\Sigma_{r+1}}L_\beta$라는 뜻으로 쓰자. $f\colon w\to\mathrm{Ord}$가 $A$의 **안정적 실현**이라는 것은 $f$가 엄격히 증가하고 다음을 만족한다는 뜻이다.

$$
i\prec_r j\quad\Longrightarrow\quad f(i)\triangleleft_r f(j).
$$

정의가 요구하는 것은 표시된 화살표의 보존이다.
그림에 화살표를 그리지 않은 두 서수 사이에도 추가적인 초등성이 성립할 수 있다.
예컨대 그림 4는 $f(R)\triangleleft_2 f(H)$와 $f(U)\triangleleft_0 f(V)$를 요구한다.
전자는 $\Sigma_3$-초등성이므로 낮은 두 단계도 포함한다. [Hunter, 정리 2.7의 안정적 실현][bm]

2021년에 Hunter는 행별 조상과 PoR 관계의 대응을 지적했고, 2022년에 Renrui Qi는 이 관점을 BMS의 종료성 문제에 적용했다.
Qi는 후일의 회고에서 BMS와 PoR 사이의 연결을 하향 반사의 관점에서 설명한다. [Qi의 회고][qibg]
Hunter의 논문은 안정성을 이용한 반사 보조정리와 정렬성 증명을 제시한다. [Hunter의 논문][bm]

<!-- page -->

### 왜 블록을 늘려도 실현의 높이는 낮아지는가

행렬의 높이 $h$와 구별하여, 실현 $f$의 **서수 상계** 중 가장 작은 것을 택한다.
즉 $o(A)$는 어떤 안정적 실현의 모든 값이 $\xi$ 미만이 되는 최소의 $\xi$다.
비어 있지 않은 유한 행렬에서는 주어진 $f$의 최소 상계가 여기서 쓰는 엄격한 의미로 $f(H)+1$이다.
빈 행렬에는 $o(\varnothing)=0$을 준다. [Hunter, 정리 2.7][bm]

$o(A)$를 달성하는 실현을 고르고 $\beta=f(H)$, $\alpha=f(b)$라 하자. $b=p_t(H)$이므로 $\alpha\triangleleft_t\beta$이다.
$G$의 값들을 $X$로, $B_0$의 값들을 $Y$로 묶으면 $X\subseteq\alpha$이고 $Y\subseteq[\alpha,\beta)$이다.
필요한 것은 $Y$의 순서와 유한 개의 안정성 화살표를 유지하며 **$X$ 위, $\alpha$ 아래에 $Y'$를 다시 실현**하는 일이다.

**반사가 보존해야 하는 세 종류의 화살표.** $u\mapsto u'$를 $Y$에서 $Y'$로의 순서 보존 대응이라 하자. Hunter의 보조정리 2.6은 그 정리의 범위 $\omega<\alpha\triangleleft_t\beta<\sigma$에서 다음을 준다.
여기서 $\sigma$는 어떤 $\eta>\sigma$에 대해 모든 $r$에서 $\sigma\triangleleft_r\eta$인 최초의 서수다.

| 기존 화살표 | 새로 필요한 화살표 |
|---|---|
| $x\triangleleft_r u$, $x\in X$, $u\in Y$ | $x\triangleleft_r u'$ |
| $u\triangleleft_r v$, $u,v\in Y$ | $u'\triangleleft_r v'$ |
| $u\triangleleft_s\beta$, $u\in Y$, $s<t$ | $u'\triangleleft_s\alpha$ |

증명에서는 $X$를 매개변수로 삼아 필요한 유한한 관계들을 동시에 요구하는 $\Sigma_{t+1}$ 존재명제를 만든다.
$Y$가 $L_\beta$에서 증인 역할을 하므로, 초등성에 의해 $L_\alpha$ 안에서 증인 $Y'$를 얻는다.
마지막 줄의 $s<t$가 제6절의 상승 조건과 만나는 지점이다.
그림 4에서 $t=2$이고 머리 $H$의 $0,1$-부모는 모두 $R$이다.
$R$의 값을 $\alpha$ 아래의 $\alpha'$로 옮기면 $\alpha'\triangleleft_0\alpha$와 $\alpha'\triangleleft_1\alpha$가 따라야 한다.
이는 $A[1]$에서 $R$이 다음 블록의 첫 마디 $R'$의 $0,1$-부모가 된 것에 대응한다.
$2$행에서는 그 연결을 요구하지 않는다. [Hunter, 보조정리 2.5(iii), 2.6][bm]

**한 번의 전개.** $G$에는 $X$를 그대로 두고, $B_0$에는 낮춰 얻은 $Y'$를, 새 $B_1$에는 기존 값 $Y$를 붙인다.
종이 위에서 새 블록이 붙는 곳은 오른쪽이다.
서수 해석에서는 **기존 값들을 맨 오른쪽 블록에 보존하고 그 앞에 더 낮은 실현을 넣는다.**

| 배열 | 접두부 $G$의 값 | $B_0$의 값 | 오른쪽 끝의 값 |
|---|---|---|---|
| 절단 전 $A$ | $X$ | $Y$ | 머리 $H$에 $\beta$ |
| 전개 후 $A[1]$ | $X$ | $Y'$ | 새 블록 $B_1$에 $Y$ |

이를 반복하면 $A[n]$의 모든 값이 옛 머리의 값 $\beta$ 미만에 들어간다.
부모가 없는 머리와 $n=0$인 경우에는 끝점만 삭제하면 된다.
따라서 비어 있지 않은 표준 $A$에 대해 $o(A[n])\le\beta<o(A)$이다.
표준 행렬의 순서가 전개로 생성되고 사전식 비교와 일치하므로 이 감소에서 BM4의 정렬성이 따른다. [Hunter, 정리 2.7][bm]

이 논증이 PoR과 공유하는 수학적 내용은 **고정된 매개변수 위에서 유한한 관계구조를 아래로 반사하는 성질**이다.
$L$의 초기구간이나 Carlson형 순수 구조에서 이 반사를 확보하면, 두 해석 모두 같은 방식으로 감소하는 서수값을 준다. BM4 전체의 정확한 순서형이나 특정 이론의 증명론적 서수와의 등식에는 별도의 양방향 비교가 필요하다. [유한 행에서의 반사와 종료 정리][porbms]

<!-- page -->

### 참고문헌과 계산 자료

1. Laurie Kirby · Jeff Paris, *Accessible Independence Results for Peano Arithmetic*, Bulletin of the London Mathematical Society 14 (1982), 285–293. 게임은 286–287쪽, 서수 할당은 292쪽에 있다. [논문][kp]
2. Rachel Hunter, *Well-Orderedness of the Bashicu Matrix System*, arXiv:2307.04606, v3 (2024). 정의 1.1은 BM4, 보조정리 2.1–2.5는 순서와 조상 관계, 보조정리 2.6과 정리 2.7은 반사와 정렬성을 다룬다. [전문][bm]
3. P進大好きbot, 「ペア数列の停止性」(2018). Buchholz 표기를 통한 두 행 체계의 종료성 증명. Naruyoko의 후속 결과는 표준 페어 수열의 대응이 도달하는 구간을 다룬다. [원문][pss] · [후속 정리와 형식화][trans]
4. Timothy J. Carlson, *Elementary Patterns of Resemblance*, Annals of Pure and Applied Logic 108 (2001), 19–77. [원문][carlson1] · [출판본](https://doi.org/10.1016/S0168-0072(00)00040-3)
5. Timothy J. Carlson, *Patterns of Resemblance of Order 2*, 서두에 나오는 $\mathcal R_2$ 정의. [저자 원고][carlson2]
6. ReflectingOrdinal, [*A proof of termination of BMS*][reflecting]. Googology Wiki, 2022년 2월 16일.
7. koteitan, *Termination Proof of the Bashicu Matrix System for Every Number of Rows via $\Sigma_n$-Elementary Substructures*. 고정 행 수에서의 $\mathcal R_h$ 라벨, 유한 반사 및 종료성 정리를 명시한다. [수학적 설명과 Lean 코드 안내][porbms]
8. Bashicu의 BM4 BASIC 프로그램과 Fish의 **basmat** 계산기. [BM4 프로그램][code] · [basmat 사용 설명](https://kyodaisuu.github.io/basmat/) · [웹 계산기][fish]
9. koteitan, **yaBMS**. 주어진 행렬에 대해 BM4 전개 한 단계를 실행하는 계산기. [웹 계산기][yabms] · [소스 코드](https://github.com/koteitan/yaBMS)

[kp]: https://doi.org/10.1112/blms/14.4.285
[bm]: https://arxiv.org/html/2307.04606v3
[pss]: https://googology.fandom.com/ja/wiki/ユーザーブログ:P進大好きbot/ペア数列の停止性
[trans]: https://github.com/koteitan/pss-proof/tree/main/bijectivity
[carlson1]: https://people.math.osu.edu/carlson.6/research/patterns.pdf
[carlson2]: https://people.math.osu.edu/carlson.6/research/patternstwofinal.pdf
[porbms]: https://github.com/koteitan/bms-elem-pattern/blob/main/proof/bms/README-en.md
[code]: https://github.com/kyodaisuu/basmat/blob/master/basic/BM4.yab
[yabms]: https://koteitan.github.io/yaBMS/js/
[fish]: https://gyafun.jp/ln/basmat.cgi
[reflecting]: https://googology.fandom.com/wiki/User_blog:ReflectingOrdinal/A_proof_of_termination_of_BMS
[qibg]: https://github.com/QiRenrui/basic-laver-pattern/blob/main/laver-tables-background.md

