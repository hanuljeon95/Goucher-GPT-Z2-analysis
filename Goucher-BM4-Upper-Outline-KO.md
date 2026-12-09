# Goucher의 이차 산술 상한 증명

최소원소 원리의 증명에서 유한 하강열 트리의 BM4 랭킹까지

기준 판본은 Adam P. Goucher의 [z2_eq_bm4, 커밋 fd800ec][uo-repo]입니다.

## 1. 한 증명에서 얻는 서수 상계

자연수 위의 재귀적 선형순서 $R$을 하나 고르고, $y$가 $x$보다 앞선다는 관계 $yRx$를 산술식 $\varphi(y,x)$로 나타냅시다. 비어 있지 않은 모든 집합에 $R$에 관한 최소원소가 있다는 명제는 다음과 같습니다.

$$
M_\varphi=\forall Y\bigl[(\exists a\,a\in Y)\to\exists x\bigl(x\in Y\land\forall y\,(\varphi(y,x)\to y\notin Y)\bigr)\bigr].
$$

이 명제의 유한한 $Z_2$ 증명 $D$가 주어졌을 때, $R$의 정렬형이 얼마나 큰지 어디까지 알 수 있을까요? 여기서 $Z_2$는 수 변수와 집합 변수를 구분하는 고전 1차 Hilbert 체계이고, 임의의 이차식에 대한 comprehension을 허용합니다.

Goucher는 $D$와 $\varphi$로부터 자연수 $V$를 정합니다. 생성된 BM4 행렬들의 집합을 $B$라 하고, $b$에서 한 번 이상 엄격한 전개를 거쳐 $a$에 이를 때 $a\prec b$라고 씁시다. 높이 $h$의 시작 행렬을 $E_h$, $b$ 아래의 초기구간을 $B_{<b}=\{a\in B:a\prec b\}$라고 하겠습니다. **$(B,\prec)$가 정렬순서라는 가정 아래**, 상한 정리는 다음 순서매장을 줍니다.

$$
(\mathbb N,R)\hookrightarrow (B_{<E_{V+3}},\prec).
$$

따라서 $M_\varphi$의 증명이 있는 재귀적 선형순서들의 정렬형에 대해 상한을 취하면 $|Z_2|_{\mathrm{WO}}\le\operatorname{ot}(B)$를 얻습니다. 각 증명에 대한 더 세밀한 정보는 식에 남아 있는 $V$입니다. $E_{V+3}$은 아래에서 프로그램을 실행하거나 외부에서 어떤 수를 답할지 정하기 전에 이미 정해져 있습니다. [서수의 정의][uo-present] · [증명별 매장 정리][uo-embed]

### 증명 하나를 따라가며 만나게 될 네 대상

1. **생산자 $P_D$.** 증명 $D$를 읽어, 결론의 증거를 다음 계산에 전달할 코드를 만듭니다.
2. **닫힌 명령 $c_D$.** 최소원소 후보를 받으면 더 작은 원소를 요구하는 프로그램을 $P_D$에 연결합니다.
3. **실행 상태의 행렬 $A(q)$.** $c_D$가 한 단계 진행할 때마다 이 행렬이 엄격히 감소합니다. 그동안 외부에서 어떤 수들을 답했는지도 추적합니다.
4. **하강열의 랭킹 $h(s)$와 원소의 랭킹 $f(x)$.** $R$에서 하강열을 한 항 연장할 때마다 그에 맞춰 실행도 진행할 수 있습니다. 이 성질을 써서 실행 상태에 붙어 있던 행렬을 하강열 $s$에, 나아가 원소 $x$ 자체에 붙입니다.

## 2. Hilbert 증명에 생산자를 붙이는 방법

### 2.1 번역은 증명나무의 각 마디에 무엇을 붙이는가

$Z_2$ 증명에서 공식 $A$가 나오는 마디를 하나 잡읍시다. 그 마디까지의 부분증명 $D$가 알려 주는 것은 “$A$의 증거를 받으면 무엇을 할지 정해 주면, 거기에 증거를 넘겨줄 코드를 만들 수 있다”는 것입니다. 아래의 증명나무에서는 이를 $\vdash_F A\;[P_D]$로 적겠습니다. $F$는 $A$에 허용된 자유변수들의 종류 목록이고, 대괄호 안은 우리가 마디에 붙인 생산자입니다. 원래 Hilbert 증명은 $\vdash_F A$까지만 기록합니다. [Hilbert 증명나무의 정의][uo-hilbert]

할당 $\eta$에서 $A$를 해석한 타입을 $[A]_\eta$라고 씁니다. $K(a)$는 $a$ 타입의 값을 받아 나머지 계산을 수행하는 continuation의 타입입니다. $\mathsf{proc}(a,b)$ 타입의 값을 호출할 때는 $a$ 타입의 인자와 결과를 받을 $K(b)$ 타입의 continuation을 함께 넘깁니다. 전칭값을 호출할 때는 수 또는 집합 $u$를 고르고, 그 $u$에서의 증거를 받을 continuation을 넘깁니다. Goucher의 해석에서 수의 영역은 $\mathbb N$, 집합의 영역은 $\mathcal P(\mathbb N)$입니다. [타입에 따른 호출 인자][uo-slots]

생산자 $P_D$는 자연수 $b_D$와 코드 생성 함수 $\mathrm{emit}_D$의 쌍입니다. $b_D$는 타입의 행 상한 $V$와 명령의 지역 등급 $d$를 얼마 이상으로 잡아야 하는지 정합니다. 호출하면 다른 등급에 저장된 몸체로 들어갈 수 있으므로, 이 $d$에서 실행 길이를 읽을 수는 없습니다. $\Gamma$는 명령에서 참조할 슬롯과 그 타입의 목록입니다. 번역은 증명나무의 각 마디에서 다음 성질을 보입니다.

$$
V,d\ge b_D,\qquad (k:K([A]_\eta))\in\Gamma \qquad\Longrightarrow\qquad \Gamma\vdash_V^d \mathrm{emit}_D(\eta,k).
$$

오른쪽에는 명령만 옵니다. $k$는 그 명령이 사용할 참조이고, $\eta$는 공식의 자유변수에 값을 주는 할당입니다. Lean의 `emit`은 명령에 더해, 내부의 `fresh`마다 원천 공식과 할당이 있고 외부 요청 `first`와 `next`는 이 코드에서 발생하지 않는다는 증거도 줍니다. 이 두 요청은 3절에서 상대편 프로그램을 연결할 때 등장합니다. 위 식에서는 문맥과 등급에서 정해지는 인자를 생략했습니다. [생산자의 정의][uo-prod] · [명령의 출처 조건][uo-source-cert]

실제 상한 증명은 입력 $D$의 집합 등호 $U=W$를 $\forall n\,(n\in U\leftrightarrow n\in W)$로 옮기는 전처리로 시작합니다. `prepareRestricted`가 얻는 나무는 원시적인 집합 등호 치환과 외연성 공리를 잎으로 쓰지 않으며, 산술식 $\varphi$에 대한 결론 $M_\varphi$는 그대로입니다. `leaves`가 이 나무의 공리 발생마다 생산자를 제공하면, `compile`은 마지막 추론을 따라 재귀하여 두 전제가 있는 MP에서는 두 생산자를, 일반화에서는 한 생산자를 조립합니다. 여기서는 원래 증명에 별도의 가정이 없으므로 컴파일러의 추가 가정 슬롯은 빈 목록입니다. [등호 전처리][uo-ext] · [공리의 생산자 선택][uo-zcompiler] · [증명나무에 대한 재귀][uo-compile]

### 2.2 두 공리에서 시작해 닫힌 정리에 이르기까지

Lean에 있는 공리와 추론 규칙으로 작은 증명을 하나 만들어 처음부터 끝까지 번역해 봅시다. $E(t)$를 $t+0=t$, $H$를 $\forall m\,E(m)$, $S$를 자연수의 후속자 기호라고 쓰겠습니다. 목표는 $\forall n\,E(Sn)$입니다. 왼쪽 잎은 $Z_2$의 덧셈 공리 $H$이고, 오른쪽 잎은 $H$를 항 $Sn$에 특수화하는 논리 공리입니다. $\vdash_n$은 수 변수 $n$을 자유롭게 쓸 수 있다는 뜻이고, $\vdash_{\varnothing}$은 자유변수가 없다는 뜻입니다.

$$
\dfrac{\dfrac{\overline{\vdash_n H\;[P_0]}\quad \overline{\vdash_n H\to E(Sn)\;[P_{\mathrm{sp}}]}}{\vdash_n E(Sn)\;[P_1]}\ {\scriptstyle\mathrm{MP}}}{\vdash_{\varnothing}\forall n\,E(Sn)\;[P_2]}\ {\scriptstyle\forall}
$$

수평선 위에는 그 추론의 전제들을 두었습니다. 두 잎의 생산자를 정하면 $P_1=\mathsf{mp}(P_0,P_{\mathrm{sp}})$이고 $P_2=\mathsf{generalize}(P_1)$입니다. 전칭 특수화 $H\to E(Sn)$는 **전제 없는 공리**이고, 이를 $H$와 결합하는 추론이 MP입니다. 맨 아래의 전칭 일반화는 $n$이 자유로운 전제 하나를 받아 그 $n$을 묶습니다. [덧셈 공리][uo-addzero] · [전칭 특수화 공리][uo-spec-ax] · [컴파일러의 두 추론][uo-mp]

두 잎이 넘기는 값도 다릅니다. $P_0$는 자연수 $m$을 받아 $E(m)$의 증거를 건넬 수 있는 전칭값을 넘깁니다. $P_{\mathrm{sp}}$는 그 전칭값 $v$와 $E(Sn)$의 증거를 받을 참조 $k$를 인자로 받는 절차 $f$를 넘깁니다. $\eta(n)=u$라면 $f$의 몸체는 $\mathsf{call}(v,S(u),(k))$입니다. 두 잎을 MP에 연결하면 $P_0$가 넘긴 값이 바로 $f$의 첫 인자가 됩니다. [산술 공리의 생산자][uo-arith-leaf] · [특수화 절차의 몸체][uo-specialize]

이 예에서 $b_D$를 계산해 봅시다. 등식의 등급은 $0$, 전칭문의 등급은 몸체의 등급보다 $2$ 큽니다. 등급이 $r,s$인 두 공식이 이루는 함의의 등급은 $\max(r,s+1)+1$입니다. 따라서 $H$의 등급은 $2$이고 $H\to E(Sn)$의 등급은 $3$입니다. 일곱 산술 공리에는 각 공리가 표준 자연수에서 참이라는 사실로 만든 생산자가 있습니다. 덧셈 공리에 이 생산자를 택하면 $b_0=3\cdot2+2=8$이고, 특수화 공리에서는 $b_{\mathrm{sp}}=0+16=16$입니다. MP를 거치면 $b_1=8+16+2+3+4=33$이 되고, 일반화하면 $b_2=33+0+5=38$이 됩니다. [산술 공리의 상계][uo-arith-limit] · [공식의 등급][uo-slots]

결론이 닫힌 문장이므로 빈 할당 $\varnothing$에서 $k$ 하나만 있는 문맥을 잡아도 됩니다. 그러면 이 나무의 번역 결과는 다음 판단의 명령입니다.

$$
k:K([\forall n\,E(Sn)]_{\varnothing})\ \vdash_{38}^{38}\ \mathrm{emit}_{D_2}(\varnothing,k).
$$

여기서 $D_2$는 위의 나무 전체입니다. $38$은 방금 명시한 잎의 생산자로 계산한 상계입니다. Lean의 일반 진입점에서는 이론 공리 생산자의 존재증명에 `Classical.choice`를 적용해 하나를 고릅니다. [잎의 선택][uo-zcompiler]

### 2.3 MP의 두 전제를 두 개의 alloc으로 잇기

일반적인 MP로 돌아갑시다. $D_a$가 $A$를, $D_f$가 $A\to B$를 증명하고, $\Gamma$에는 $B$의 증거를 기다리는 $k:K(b)$가 있습니다. 여기서 $a=[A]_\eta$, $b=[B]_\eta$, $t=[A\to B]_\eta=\mathsf{proc}(a,b)$입니다. 두 전제에 줄 새 참조는 $k_a:K(a)$와 $k_f:K(t)$입니다. $b_a,b_f$는 두 전제 생산자의 구성 상계입니다.

그림을 읽기 위해 `alloc`의 두 전제를 먼저 구별합시다. $\mathsf{alloc}_T^e(\vec z,B,h.c)$는 $\vec z$에 나열한 슬롯을 포획하여 등급 $e$의 몸체 $B$를 저장하고, 새 참조 $h:T$를 쓸 수 있는 $c$로 진행합니다. **왼쪽 전제는 $h$가 호출될 때 쓸 몸체**, **오른쪽 전제는 저장 직후 들어갈 명령**입니다. $T$가 continuation이면 호출 인덱스는 $()$ 하나여서 $B$의 유일한 분기만 적을 수 있습니다. [명령의 생성자][uo-command]

$\Delta=(f:t,k:K(b))$라 놓고, $x:a$는 $f$에 넘길 인자라고 합시다. $x,\Delta$는 $\Delta$의 맨 앞에 $x$의 슬롯을 붙인 문맥입니다. 그림에서는 행 상한 $V$가 공통이라 $\vdash^e$로 줄였습니다. $c_0$는 전제 없는 호출 규칙으로 만들고, $c_a$와 $c_f$의 유도는 두 부분증명에 대한 귀납가정에서 가져옵니다.

$$
c_0=\mathsf{call}(f,(),(x,k)),\qquad c_a=\mathrm{emit}_{D_a}(\eta,k_a),\qquad c_f=\mathrm{emit}_{D_f}(\eta,k_f).
$$

$$
\dfrac{\dfrac{\overline{x,\Delta\vdash^{0} c_0}\ {\scriptstyle\mathsf{call}}\qquad k_a,\Delta\vdash^{b_a}c_a}{\Delta\vdash^{b_a+1}c_1}\ {\scriptstyle\mathsf{alloc}\,k_a}\qquad k_f,\Gamma\vdash^{m}c_f}{\Gamma\vdash^{m+1}c_{\mathrm{MP}}}\ {\scriptstyle\mathsf{alloc}\,k_f}
$$

안쪽 `alloc`은 $f,k$를 포획하고, 바깥 `alloc`은 $k$만 포획합니다. 나무의 안쪽 결론과 맨 아래 결론을 명령으로 쓰면 다음 두 줄입니다.

$$
\begin{aligned}
c_1 &= \mathsf{alloc}_{K(a)}^{0}\bigl((f,k),c_0,k_a.c_a\bigr),\\
c_{\mathrm{MP}} &= \mathsf{alloc}_{K(t)}^{b_a+1}\bigl((k),c_1,k_f.c_f\bigr).
\end{aligned}
$$

실행은 맨 아래에서 $k_f$를 설치한 뒤 **오른쪽의 $c_f$**로 들어갑니다. $D_f$가 함수 $f$를 $k_f$에 넘기면 $c_1$이 $k_a$를 설치하고 $c_a$로 들어갑니다. $D_a$가 $x$를 $k_a$에 넘기면 비로소 $c_0$가 $f$를 $(x,k)$로 호출합니다. 이때 $V,m+1$을 모두 $b_a+b_f+\mathrm{rank}(A)+\mathrm{rank}(A\to B)+4$ 이상으로 잡으면 그림의 모든 등급 조건이 충족됩니다. 2.2절에서는 $D_f$가 오른쪽의 특수화 공리이고 $D_a$가 왼쪽의 덧셈 공리입니다. [Lean의 `mp`와 포획 목록][uo-mp]

### 2.4 전칭 일반화에서 누가 수를 고르는가

전제 $D_0$에서 자유롭게 쓰던 $z$의 종류를 $s$라 합시다. $P_0'$를 그 전제의 생산자, $b_*$를 그 상계라 쓰겠습니다. 결론의 타입은 $G=[\forall z^s A(z)]_\eta$이고 그 값을 받을 슬롯은 $k:K(G)$입니다. 어떤 $u\in I_s$가 선택되면 $a_u=[A]_{\eta[z:=u]}$라고 씁니다. 그때 전제의 코드를 실행하려면 새로운 $k_u:K(a_u)$가 필요합니다. 이 $k_u$는 훗날 전칭값 $g$를 $u$에서 호출하는 쪽이 함께 넘깁니다.

$$
\dfrac{\bigl(k_u:K(a_u)\vdash_V^{b_*} c_u\bigr)_{u\in I_s}\qquad \overline{g:G,\Gamma\vdash_V^{m} c_r}\ {\scriptstyle\mathsf{call}}}{\Gamma\vdash_V^{m+1}\mathsf{alloc}_G^{b_*}\bigl([],u\mapsto c_u,g.c_r\bigr)}\ {\scriptstyle\mathsf{alloc}\,g}
$$

왼쪽의 $c_u$는 $\mathrm{emit}_{D_0}(\eta[z:=u],k_u)$이고, 오른쪽의 $c_r$는 $\mathsf{call}(k,(),(g))$입니다. 우선 포획 슬롯이 없는 전칭값 $g$를 저장하고 이를 $k$에 넘깁니다. 나중에 $\mathsf{call}(g,u,(k_u))$가 들어와야 $c_u$가 실행됩니다. 왼쪽의 첨자 $u\in I_s$는 같은 전제 $D_0$에서 얻는 몸체들의 메타수준 가족입니다. 수 변수이면 $I_s=\mathbb N$이고 집합 변수이면 $I_s=\mathcal P(\mathbb N)$입니다. 일반화의 상계 $b_*+\mathrm{rank}(A)+5$는 어느 $u$를 택하든 같습니다. [Lean의 `generalize`][uo-mp]

2.2절의 결론을 받을 사람이 $g$를 $u=2$에서 호출했다고 합시다. 이제 $P_1$이 쓰는 $k$는 $E(S2)$의 증거를 기다리는 $k_2$입니다. 2.3절의 마지막 호출은 $\mathsf{call}(f,(),(v,k_2))$가 됩니다. 여기서 특수화 절차 $f$의 몸체를 펼치면 $\mathsf{call}(v,3,(k_2))$입니다. $3$은 전칭값 $v$를 어느 수에서 쓸지 정하는 인덱스이고, $k_2$에는 $3+0=3$의 증거가 전달됩니다. [특수화의 호출][uo-specialize]

Hilbert 나무에서 자유변수를 다루는 두 규칙의 경우도 적어 둡시다. 왼쪽의 $\sigma$는 $F$의 각 변수에 자유변수 문맥 $G$의 항을 대입합니다. 오른쪽의 $A^\uparrow$는 $A$를 새 변수 $z$까지 허용하는 문맥에서 읽은 공식입니다. $z$는 $A$에 나타나지 않습니다.

$$
\dfrac{\vdash_F A\;[P]}{\vdash_G A[\sigma]\;[P_{\mathrm{sub}}]}\qquad\qquad \dfrac{\vdash_{z^s,F} A^\uparrow\;[P]}{\vdash_F A\;[P_{\mathrm{str}}]}.
$$

**자유 대입**의 생산자 $P_{\mathrm{sub}}$는 $\eta$로 대입항들을 평가해 할당 $\sigma^*\eta$를 얻고, $P$를 그 할당과 같은 $k$로 실행할 코드를 만듭니다. **자유변수 제거**의 생산자 $P_{\mathrm{str}}$는 `Classical.choice`로 $u\in I_s$ 하나를 골라 $P$에 $\eta[z:=u]$와 $k$를 넘깁니다. $z$가 $A$에 나타나지 않으므로 이 할당에서 $A^\uparrow$를 해석해도 $k$가 기다리던 타입이 나옵니다. 두 규칙 모두 전제의 상계를 그대로 씁니다. [자유 대입과 변수 제거][uo-free]

### 2.5 귀납 공리의 잎 안에서 일어나는 일

Hilbert 나무에서 귀납은 전제 없는 이론 공리입니다. 그 잎에 붙이는 생산자 안에서는 다음 명제의 증거를 만듭니다. $X$와 전제의 두 증거를 받으면 우선 $\forall n\,(n\in X)$의 전칭값을 넘겨줍니다. 두 증거는 실제로 CPS로 부호화한 연언에서 꺼내 씁니다.

$$
\forall X\Bigl[\bigl(0\in X\land\forall i\,(i\in X\to i+1\in X)\bigr)\to\forall n\,(n\in X)\Bigr].
$$

이 전칭값에 $n=2$가 요청되었다고 합시다. $T_i=\mathsf{mem}(i,X)$라 쓰고, 귀납 단계의 타입을 $U_X=\mathsf{all}_N(i\mapsto\mathsf{proc}(T_i,T_{i+1}))$라 합시다. 지금의 문맥은 $\Gamma_*=(k_2:K(T_2),v_0:T_0,s_X:U_X)$입니다. $v_0$와 $s_X$는 기저와 귀납 단계의 증거이고, $k_2$는 요청자가 결과를 받으려고 넘긴 참조입니다. 프로그램은 $k_1:K(T_1)$을 먼저 설치한 뒤 $k_0:K(T_0)$를 설치합니다. 그래야 $k_1$은 $k_2$를, $k_0$는 $k_1$을 포획할 수 있습니다.

$i=0,1$에 대해 $\Delta_i=(v_i:T_i,s_X,k_{i+1}:K(T_{i+1}))$라 합시다. $B_i$는 $k_i$의 몸체입니다. 이 몸체는 $s_X$를 $i$에서 호출해 절차 $f_i:\mathsf{proc}(T_i,T_{i+1})$를 받고, $\mathsf{call}(f_i,(),(v_i,k_{i+1}))$로 이어갑니다. $c_{\mathrm{start}}=\mathsf{call}(k_0,(),(v_0))$라 두면, 두 몸체를 설치하는 명령의 유도는 다음과 같습니다.

$$
\dfrac{\Delta_1\vdash_V^1 B_1\qquad \Delta_0\vdash_V^1 B_0\qquad \overline{k_0,k_1,\Gamma_*\vdash_V^1 c_{\mathrm{start}}}\ {\scriptstyle\mathsf{call}}}{\Gamma_*\vdash_V^2\mathsf{allocBatch}^{1}(L_2,c_{\mathrm{start}})}\ {\scriptstyle\mathsf{allocBatch}}
$$

여기서 $L_2$는 순서대로 $k_1$에 $(s_X,k_2)$와 $B_1$을, $k_0$에 $(s_X,k_1)$과 $B_0$을 저장하는 목록입니다. 몸체가 두 개 있어도 `allocBatch`는 지역 등급 $2$인 한 명령입니다. $c_{\mathrm{start}}$가 $v_0$를 넘기면 첫 귀납 단계의 결과는 $k_1$로, 다음 단계의 결과는 $k_2$로 갑니다. $n=0$인 경우에는 목록이 비어 있어서 기저 토큰을 요청자의 continuation에 바로 넘깁니다. [`forward`, `plan`, `emit`][uo-ind-plan]

일반적인 $n$에서도 같은 방법으로 $n$개의 몸체와 포획 목록을 만듭니다. $n$에 대한 재귀를 수행하는 것은 Lean의 `plan`이고, 생성된 목록을 실행할 명령이 `allocBatch`입니다. 각 요청에서 목록의 길이는 달라지지만 귀납 공리 전체에 제시된 생산자의 상계는 $20$입니다. [귀납 공리의 바깥 전칭값과 생산자][uo-ind]

### 2.6 Comprehension의 잎에서 fresh가 놓이는 자리

이번에는 공식 $\theta(z,\vec p)$의 매개변수에 할당 $\eta$를 고정하고, $\exists Y\,\forall n\,(n\in Y\leftrightarrow\theta(n,\vec p))$의 증거를 만들어 봅시다. 각 수 $n$에서 $D_n=[\theta(z,\vec p)]_{\eta[z:=n]}$이라 쓰겠습니다. 이 타입들은 모두 같은 행 $r=\mathrm{rank}(\theta)$를 가지므로 가족 $D=(D_n)_{n\in\mathbb N}$을 이룹니다. 새 이름 $Y$에 대해 $\mu_n=\mathsf{mem}(n,Y)$라 합시다. $m:\mathsf{marker}(Y,r,D)$는 $\mu_n$의 토큰과 $D_n$의 값 사이를 오갈 때 쓰는 참조입니다. [공식 해석과 이 가족의 대응][uo-ca]

$E$는 존재문 전체의 타입, $G_Y$는 $Y$에서의 전칭문 타입, $I_{Y,n}$은 그 안의 동치식 타입입니다. $k:K(E)$가 들어 있는 문맥을 $\Gamma$라 합시다. $\Gamma_m=(m,\Gamma)$와 $\Delta_{Y,n}=(k_n:K(I_{Y,n}),m)$에서 $m$의 타입은 위와 같습니다. $V\ge r+20$, $d\ge20$이라 두고 `fresh`와 그 직후의 `alloc`을 함께 펼쳐 봅시다.

$$
\dfrac{\left(\dfrac{\bigl(\Delta_{Y,n}\vdash_V^5 B_{Y,n}\bigr)_{n\in\mathbb N}\qquad g:G_Y,\Gamma_m\vdash_V^{d-2}W_Y(g,k)}{\Gamma_m\vdash_V^{d-1} C_Y}\ {\scriptstyle\mathsf{alloc}\,g}\right)_{Y\in I_S}}{\Gamma\vdash_V^d\mathsf{fresh}_D(Y,m.C_Y)}\ {\scriptstyle\mathsf{fresh}}
$$

맨 아래의 `fresh`는 이름 $Y$마다 몸체 하나를 요구합니다. $Y$는 집합 영역 $I_S$의 매개변수이고, 문맥에 새로 들어가는 슬롯은 그 선언을 가리키는 $m$입니다. 그 몸체 $C_Y$는 $m$ 하나를 포획하는 전칭값 $g$를 저장합니다.

$$
C_Y=\mathsf{alloc}_{G_Y}^5\bigl((m),n\mapsto B_{Y,n},g.W_Y(g,k)\bigr).
$$

왼쪽 전제 $B_{Y,n}$은 나중에 $g$를 $n$에서 호출할 때 $k_n$에 동치식의 증거를 넘기는 몸체입니다. 오른쪽의 $W_Y(g,k)$는 Lean의 `witness`가 생성하는 명령입니다. $g$를 포획한 존재 증거를 $k$에 넘기고, 그 증거가 사용되면 상대의 전칭값을 $Y$에서 호출해 $g$를 전달합니다. [`schema`와 `witness`][uo-ca-body]

$B_{Y,n}$은 함의 두 개를 구현하는 절차를 각각 `alloc`으로 저장하고 이를 CPS 연언으로 묶습니다. 두 절차가 호출될 때의 몸체를 쓰면 $m$이 왜 필요한지 보입니다. 첫 줄에서 $z$는 소속 토큰이고, 둘째 줄에서 $z$는 `pack`이 새로 바인딩하는 토큰입니다.

$$
\begin{aligned}
z:\mu_n,\ k_\theta:K(D_n),\ m &\vdash_V^0 \mathsf{unpack}_n(m,z,k_\theta),\\
v:D_n,\ k_\mu:K(\mu_n),\ m &\vdash_V^1 \mathsf{pack}_n\bigl(m,v,z.\mathsf{call}(k_\mu,(),(z))\bigr).
\end{aligned}
$$

한 방향에서는 저장해 둔 $D_n$의 값을 꺼내고, 다른 방향에서는 받은 $D_n$의 값을 담아 소속 토큰을 건넵니다. 두 방향에서 같은 $m$을 쓰므로 두 증거가 같은 $Y$의 선언을 가리킵니다. 공리의 매개변수 $\vec p$가 남아 있으면 바깥에서 2.4절과 같은 전칭값을 거듭 만들어 공리를 닫습니다. [동치식의 두 몸체][uo-ca-body] · [매개변수의 전칭 폐쇄][uo-ca-close]

이제 1절의 증명 $D$로 돌아갑시다. 방금 본 방식으로 각 잎에 생산자를 붙이고 실제 $D$의 마지막 추론까지 올라가면, 뿌리에는 $\vdash_{\varnothing} M_\varphi\;[P_D]$가 적힙니다. 여기까지는 $M_\varphi$의 증거를 받을 $k$를 임의로 두었습니다. 다음 절에서는 그 $k$에 연결할 프로그램을 구체적으로 고릅니다.

## 3. 최소원소 원리를 쓰는 프로그램

이제 $D$의 결론을 $M_\varphi$로 두면, 2절의 생산자는 최소원소 원리의 증거를 넘겨줄 준비가 되어 있습니다. 이 증거를 받을 continuation에는 어떤 코드를 넣어야 할까요? $M_\varphi$를 실제 논증에서 한 번 사용해 보면 그 몸체를 거의 그대로 읽어 낼 수 있습니다. 이하에서는 $\varphi(y,x)$를 $yRx$로 적고 $M_\varphi$를 $M_R$이라고 부르겠습니다.

### 3.1 최소원소 원리를 쓰는 세 줄

누군가 우리에게 “$P$는 비어 있지 않고, $P$의 어느 원소를 주어도 그보다 작은 $P$의 원소를 주겠다”고 했다고 합시다. $D$가 증명한 명제는 다음과 같습니다.

$$
M_R\;\equiv\;\forall Y\Bigl[(\exists a\,a\in Y)\to\exists x\bigl(x\in Y\land\forall y\,(yRx\to y\notin Y)\bigr)\Bigr].
$$

1. 먼저 상대에게 $P$의 원소 하나를 달라고 합니다. $a\in P$를 받으면 $M_R$을 $P$에 적용할 수 있습니다. 최소원소 후보 $x$와 함께 $p_x:x\in P$ 및 최소성의 증거 $m_x:\forall y\,(yRx\to y\notin P)$를 얻습니다.
2. 상대에게 바로 그 $x$와 $p_x$를 내밉니다. 상대가 약속을 지키면 더 작은 원소 $y$와 두 증거 $e:yRx$, $p_y:y\in P$를 줍니다.
3. $m_x$에 $y$와 $e$를 차례로 대입하면 $m_x(y)(e):y\notin P$를 얻습니다. 여기에 $p_y$를 적용하면 모순입니다.

Lean의 의미론적 보조정리에도 이 세 줄이 나옵니다. 마지막 줄의 `minimal`은 $m_x$이고, `edge`와 `found`는 상대가 방금 준 두 증거입니다. [Lean의 세 줄][uo-three]

```lean
obtain ⟨x,member,minimal⟩ := existsMin p inhabited
obtain ⟨y,edge,found⟩ := step x member
exact minimal y edge found
```

세 줄이 전체 증명에서 차지하는 자리는 다음 cut의 오른쪽 전제입니다. $H_0$는 상대의 첫째 약속 $\exists a\,(a\in P)$이고, $H_1$은 둘째 약속 $\forall x\,(x\in P\to\exists y\,(yRx\land y\in P))$입니다.

$$
\frac{D:\ \vdash M_R\qquad M_R,H_0,H_1\vdash\bot}{H_0,H_1\vdash\bot}\;\mathrm{cut}
$$

### 3.2 두 약속을 명령으로 옮기기

왼쪽 전제를 프로그램으로 옮긴 것이 2절의 $P_D$입니다. 오른쪽 전제에 해당하는 프로그램은 Goucher가 직접 작성합니다. 상대의 첫째 약속을 쓸 때 `first`를, 둘째 약속을 쓸 때 `next`를 실행합니다.

| 명령 | 프로그램이 요청하는 것 | 외부에서 답하면 실행에 생기는 것 |
|---|---|---|
| `first P` | “$P$의 원소 하나를 달라.” | 답 $a$와 소속 토큰 $p_a:\mathrm{mem}(a,P)$ |
| `next R x pₓ` | “여기 $x\in P$의 토큰이 있다. $x$보다 작은 $P$의 원소를 달라.” | 합법적인 답 $y$와 $yRx$의 증거, 그리고 새 토큰 $p_y:\mathrm{mem}(y,P)$ |

최소원소 후보 $x$는 $D$ 쪽 프로그램이 제시합니다. 그 후보보다 작은 수를 요구하는 쪽은 오른쪽 전제의 프로그램이고, 어떤 $y$를 줄지 고르는 쪽은 외부 응답자입니다. $P$에는 외부 이름 $\nu(0)$을 씁니다. 최소원소 없는 집합을 미리 만들어 놓을 필요는 없습니다. 프로그램은 필요한 순간마다 상대에게 약속한 원소를 요청합니다.

가령 $R$이 자연수의 $<$이고 $x=5$가 후보로 나왔다고 합시다. `next`에 $3$이라고 답하면, 프로그램은 후보의 최소성에 $3$과 $3<5$의 증거를 차례로 넘겨 $3\notin P$를 얻습니다. 그리고 방금 받은 $3\in P$의 토큰을 거기에 넣습니다. 후보가 $0$이라면 그보다 작은 자연수가 없으므로 그 `next`에서 합법적인 응답이 끊깁니다. 일반적인 $R$에서도 응답자가 준 $\ell:yRx$로부터 비교식용 생산자가 $[\varphi(y,x)]$의 증거를 만들어 최소성 절차에 넘깁니다. [두 요청과 최소성의 사용][uo-cons] · [비교식의 증거][uo-bridge]

Lean의 함수 `link`는 이 두 전제에 해당하는 프로그램을 연결합니다. `alloc`으로 “$M_R$의 증거 $v$를 받으면 $v$를 $P$에 특수화하고 위 논증을 수행하라”는 continuation을 저장하고 그 참조 $k:K([M_R])$를 $\mathrm{emit}_D$에 넘깁니다. $D$ 쪽 코드가 $k$를 호출하면 방금 읽은 세 줄이 실행에 들어갑니다. 여기서 $\exists x\,A(x)$와 $A\land B$는 각각 $\neg\forall x\neg A(x)$와 $\neg(A\to\neg B)$로 부호화되므로, 실제 코드에서는 $x,p_x,m_x$를 continuation을 통해 차례로 전달합니다. 이렇게 연결한 $c_D$는 빈 슬롯 목록에서 시작하는 닫힌 명령입니다. 행 상한은 $V=\mathrm{proofCap}(\varphi,D)$이고 초기 지역 등급은 $d=V+1$입니다. [`link`의 정의][uo-link] · [닫힌 명령][uo-embed]

## 4. 명령을 실행하면 BM4 행렬이 어떻게 내려가는가

$c_D$를 실행하려면 현재 명령이 가리키는 값들을 찾을 수 있어야 합니다. 그래서 실행 상태 $q$에는 현재 명령과 슬롯 타입 목록 $\Gamma$, 슬롯을 값 레코드에 연결하는 환경 $\rho$, 집합 이름의 선언표 $T$가 들어갑니다. 값 레코드에는 호출할 몸체와 그 몸체가 참조할 값들, BM4 행렬 안에서의 열 번호와 논리 주소가 들어갑니다. $T$에는 comprehension으로 도입한 집합의 원래 공식과 매개변수 할당이 남습니다. 그 공식에는 집합 양화가 있어도 됩니다. [선언표와 재명명][uo-table] · [실행 상태][uo-step]

### 한 명령이 쓰는 행렬 전개

$q$는 BM4 행렬 $A(q)$와 현재 활성 열도 가지고 있습니다. 실행 중에 어떤 값을 참조하려면 그 값이 놓인 열이 해당 행에서 활성 열의 조상이어야 합니다. 타입의 행은 $V$를 넘지 않아야 하고, 저장된 몸체에 진입할 때는 그 지역 등급에 맞는 조상 사슬도 있어야 합니다. 각 명령의 실행 규칙은 필요한 만큼 행렬을 전개해서 다음 상태에서도 이 조건들을 보존합니다.

- **`call`**은 호출할 값이 놓인 열까지 행렬을 전개합니다. 해당 행에서 그 열이 pivot으로 드러나면 저장된 몸체로 들어갑니다. 그 열에 도달하기까지의 전개가 유한하다는 데에도 BM4의 정초성을 씁니다.
- **`alloc`, `allocBatch`, `fresh`, `pack`**은 행렬을 전개해 새 레코드를 놓을 자리를 마련합니다. `allocBatch`이면 명령 하나가 유한 개의 자리를 마련할 수 있습니다.
- **`unpack`**에서는 $\theta$의 타입 행이 $r$일 때 marker가 $r+2$행에 놓입니다. 그 열을 pivot으로 드러내고 필요한 블록을 복사한 다음, 토큰 안의 값을 continuation에 넘깁니다. 이때 복사한 집합 이름과 선언의 이름을 함께 바꾸어 값의 타입을 보존합니다.
- **`first`와 `next`**는 응답 토큰을 놓을 자리를 미리 마련합니다. 어느 합법적인 답을 고르든 다음 상태의 행렬은 같습니다.

한 명령을 실행하는 동안에는 BM4 전개가 여러 번 일어날 수 있습니다. $\mathrm{Ans}(q)$를 상태 $q$에서 허용되는 답들의 집합, $q[a]$를 답 $a$에 따른 다음 상태라고 합시다. 위 조건을 만족하는 상태에서는 답을 고르기 전에 이미 다음 행렬 $A'$가 정해집니다.

$$
\forall q\;\exists A'\prec A(q)\;\forall a\in\mathrm{Ans}(q)\quad A(q[a])=A'.
$$

초기 상태 $q_0$부터 $A(q_0)\prec E_{V+3}$입니다. $E_{V+3}$을 인덱스 $V+2$로 한 번 전개한 행렬에서 실행을 시작하기 때문입니다. 따라서 무한히 이어지는 합법적 실행이 있다면 BM4에서도 무한 하강이 생깁니다. [pivot까지의 전개][uo-route] · [한 단계 실행][uo-step] · [초기 상태][uo-initial] · [초기 행렬의 상계][uo-start]

$R$에서 얼마나 내려갈 수 있는지 알려면 외부에서 받은 답도 기억해야 합니다. `next`로 $z$보다 작은 수를 요구하려면 $z\in P$의 토큰이 있어야 합니다. 실행은 빈 환경에서 시작했고 $P$는 `fresh`가 발급하는 이름과 구별됩니다. 따라서 토큰의 출처를 거슬러 올라가면 **앞선 `first`나 `next`에 $z$라고 답했던 단계**를 찾을 수 있습니다. 옛 답이 현재 환경 $\rho$에서 지워졌더라도 실행 이력에는 남아 있습니다. [토큰의 출처에 관한 보조정리 `nextAuthorized`][uo-origin]

## 5. 실행의 하강에서 정렬형의 상계로

4절의 $A(q_0)$는 실행 중에 만나는 행렬들의 상계입니다. 이 행렬로 $R$의 정렬형까지 제한하려면 무엇이 더 필요할까요? 페아노 산술의 서수 분석에서도 비슷한 물음이 생깁니다.

자유 술어 $X$를 둔 페아노 산술에서 $R$을 따른 초한귀납을 증명했다고 합시다. $x$보다 앞선 수가 모두 $X$에 속하면 $x$도 $X$에 속한다는 가정에서 $\forall x\,(x\in X)$를 이끄는 원리입니다. $X$의 여집합에 3절의 최소원소 원리를 적용해도 같은 결론을 얻습니다. 이 유한 증명을 $\omega$-규칙이 있는 체계에 매장하고 cut을 제거하면 높이 $\alpha<\varepsilon_0$인 유도를 얻습니다. 여기서 $\alpha$가 재는 것은 **유도의 높이**입니다.

바로 여기서 **boundedness 정리**를 씁니다. Pohlers의 정식화에서는 유도의 높이에 대한 귀납으로, 결론의 $X$를 ‘$R$에서 순위가 $2^\alpha$ 미만인 원소들’로 해석해도 $\forall x\,(x\in X)$가 참임을 보입니다. 모든 원소가 이 초기구간에 들어가므로 $\operatorname{ot}(R)\le 2^\alpha<\varepsilon_0$입니다. 이런 $R$들의 정렬형에 대해 상한을 취하면 $|\mathrm{PA}|_{\mathrm{WO}}\le\varepsilon_0$입니다. [Pohlers, Introduction to ordinal analysis, 슬라이드 30, 49, 71–74][uo-pohlers]

Goucher의 증명에서는 $R$ 안에서 한 걸음 내려갈 때마다 실행도 한 걸음 진행할 수 있음을 보입니다. 같은 $x$에서도 지나온 응답과 현재 continuation에 따라 행렬은 달라집니다. 그래서 먼저 유한 하강열 하나를 고르고, 그 안의 수만으로 프로그램의 요청에 답해 봅시다.

### 하강열을 한 항 연장하면

빈 열과 $x_{i+1}Rx_i$를 만족하는 모든 유한 열이 이루는 트리를 $T_R$라 합시다. 지금까지 답한 수가 모두 $s\in T_R$에 들어 있으면 그 실행은 $s$와 *호환된다*고 하겠습니다. 수가 등장한 순서와 횟수는 달라도 됩니다. $C(s)$는 이런 유한 실행들의 끝 행렬의 집합입니다. 빈 실행은 어느 $s$와도 호환되므로 $A(q_0)\in C(s)$입니다.

이제 $s$ 끝에 $y$를 붙인 열 $s^\frown y$도 $T_R$에 속한다고 합시다. $s$와 호환되는 **어느 실행에서든** 다음 명령에 따라 한 단계 더 진행할 수 있습니다.

- `first`이면 새로 붙인 $y$로 답합니다.
- `next`가 $z$보다 작은 수를 요구하면, 4절의 토큰 보조정리에 의해 $z$는 이미 답한 수이므로 $s$에 들어 있습니다. 연장된 열에서 그 $z$ 바로 다음에 오는 수로 답합니다. 예컨대 $(7,5,3)$에 $1$을 붙이면 `next(3)`에는 $1$, `next(7)`에는 $5$로 답합니다. 예전 답을 다시 물을 수 있어 하강열 전체가 필요합니다.
- 내부 명령이면 외부의 응답 없이 한 단계 진행합니다.

세 경우 모두 새 실행은 $s^\frown y$와 호환되고 행렬은 감소합니다. 이웃한 항만 비교했으므로 $R$의 추이성도 필요하지 않습니다. [`neighbor`와 `advanceRun`][uo-advance]

$$
\forall A\in C(s)\;\exists A'\in C(s^\frown y)\;(A'\prec A).
$$

### 하강열의 랭킹과 순서매장

여기서 호환되는 실행을 **어느 것이든** 고를 수 있었다는 점이 쓰입니다. 다음에 어떤 $y$를 붙일지 알기 전에, $s$에 붙일 행렬을 하나 정해 둡시다. BM4가 정렬순서이므로 $h(s)=\min_\prec C(s)$를 택할 수 있습니다. 이 최소를 달성하는 실행에서 출발해도 방금 보인 보조정리가 적용됩니다. 그다음 행렬을 $A'$라 하면 $A'\in C(s^\frown y)$입니다. $\preceq$를 $\prec$에 등호를 더한 순서로 쓰면

$$
h(s^\frown y)\ \preceq\ A'\ \prec\ h(s).
$$

따라서 $h$는 $T_R$의 가지를 따라 엄격히 내려가고 $T_R$는 정초적입니다. 행렬 $A$가 BM4에서 차지하는 순위를 $\|A\|=\operatorname{ot}(B_{<A})$라고 하면, 트리에 대한 귀납으로 각 마디 $s$의 순위는 $\|h(s)\|$ 이하입니다. 잎의 순위를 $0$으로 세면 $x$에서 끝나는 열의 순위는 $R$에서 $x$보다 앞선 초기구간의 정렬형이고, 빈 열의 순위는 $R$ 전체의 정렬형입니다. 뿌리에서 읽으면 원하는 부등식이 나옵니다.

$$
\operatorname{ot}(R)=\operatorname{rk}_{T_R}(\varnothing)\ \le\ \|h(\varnothing)\|\ \le\ \|A(q_0)\|\ <\ \|E_{V+3}\|.
$$

페아노 산술의 예에서 $2^\alpha$가 유도 하나로부터 얻은 정렬형의 상계였다면, 여기서는 $\|E_{V+3}\|$가 같은 역할을 합니다. $D$와 $\varphi$로 정한 초기 상태에서 $R$의 모든 하강열과 그 각각의 연장에 응답할 수 있다는 사실이 그 상계를 줍니다.

Lean에서는 같은 최소화를 각 원소 $x$에 곧바로 적용합니다. `atTip`은 ‘$x$에서 끝나는 어떤 하강열과 호환되는 실행이 이 행렬에 도달했다’는 조건입니다. `rankFromEntry`는 이 조건을 만족하는 행렬 중 최소를 $f(x)$로 택합니다. 이는 $x$에서 끝나는 모든 $s$에 대해 $h(s)$의 최소를 취하는 것과 같습니다. $yRx$이면 $f(x)$를 달성하는 실행을 한 단계 연장해서 $f(y)\preceq A'\prec f(x)$를 얻습니다. 따라서 $f$는 순서를 엄격히 보존하고, $R$이 선형순서이므로 단사이며 순서를 반영합니다. 이것이 1절의 순서매장입니다. [`rankFromEntry`와 `embedClosed`][uo-rank]

### 하한과의 결합

반대 방향에서는 높이 $h$를 먼저 고정하고, 초기구간 $B_{<E_h}$가 들어가는 재귀적 선형순서를 만듭니다. 전개를 검증하는 유한 증명서와 모형 내부의 반사 논증을 쓰면, 비표준 모형까지 포함해 모든 $Z_2$ 모형에서 이 순서의 최소원소 원리가 성립함을 보일 수 있습니다. 1차 완전성으로 이 원리의 Hilbert 증명을 얻습니다. $h$를 키우면 이 초기구간들이 BM4 전체에서 공종이므로 앞의 상계와 합쳐 등식이 따릅니다. 상한을 증명하는 데 필요한 메타이론을 얼마나 약화할 수 있을지는 동반 문서에서 살펴봅니다. [고정 높이에서의 Hilbert 증명][uo-lower] · [BM4의 정렬성][uo-wo] · [두 부등식의 결합][uo-eq]

[uo-repo]: https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0
[uo-present]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Comparison.lean#L16-L75
[uo-embed]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicZ2Ranking.lean#L16-L55
[uo-prod]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenCompiler.lean#L18-L31
[uo-mp]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenCompiler.lean#L49-L102
[uo-ind]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenInduction.lean#L55-L145
[uo-ca]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicComprehensionLeaf.lean#L122-L150
[uo-ext]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/PeirceSetEquality.lean#L43-L66
[uo-three]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/CounterexampleSource.lean#L62-L65
[uo-bridge]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenChallenger.lean#L82-L91
[uo-cons]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenChallenger.lean#L119-L202
[uo-link]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenChallenger.lean#L207-L217
[uo-table]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDeclarationHistory.lean#L19-L54
[uo-step]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicLinkedExecution.lean#L26-L87
[uo-route]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicExpose.lean#L58-L96
[uo-initial]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledDispatch.lean#L27-L41
[uo-start]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledExecution.lean#L77-L87
[uo-origin]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicReceiptHistory.lean#L263-L273
[uo-advance]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceRanking.lean#L23-L75
[uo-rank]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceRanking.lean#L77-L154
[uo-lower]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/FixedHeightDerivation.lean#L7-L11
[uo-wo]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/MatrixWellOrder.lean#L12-L28
[uo-eq]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean#L15-L48
[uo-pohlers]: https://www.uni-goettingen.de/de/document/download/076c91b4fdb3ba17662c7999d7ad3233.pdf/pohlers_slides.pdf#page=62
[uo-hilbert]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/Logic/FirstOrder/Derivation/Core.lean#L157-L185
[uo-slots]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicQuantified.lean#L51-L100
[uo-source-cert]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceTree.lean#L42-L51
[uo-zcompiler]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicZ2Compiler.lean#L17-L52
[uo-compile]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenCompiler.lean#L119-L137
[uo-addzero]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/SchemaChallenge.lean#L55-L83
[uo-spec-ax]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/Logic/FirstOrder/Derivation/Core.lean#L92-L97
[uo-arith-leaf]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenLeaves.lean#L79-L96
[uo-specialize]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicLogical.lean#L44-L64
[uo-arith-limit]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicArithmeticLeaves.lean#L29-L35
[uo-command]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDescriptor.lean#L53-L66
[uo-free]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenCompiler.lean#L97-L110
[uo-ind-plan]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenInduction.lean#L55-L99
[uo-ca-body]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicComprehensionLeaf.lean#L43-L114
[uo-ca-close]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicComprehensionLeaf.lean#L151-L177
