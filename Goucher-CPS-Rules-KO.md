# Goucher의 CPS 계산

**목차**

1. [구문과 실행 중 값](#cps-01)
2. [배치와 선언표](#cps-02)
3. [환경과 참조](#cps-03)
4. [실행 한 단계](#cps-04)
5. [할당과 호출](#cps-05)
6. [집합과 외부 응답](#cps-06)
7. [타입과 도입 규칙](#cps-07)
8. [열의 논리적 주소](#cps-08)
9. [새 선언과 공식](#cps-09)
10. [하한과 예약](#cps-10)
11. [전개와 설치](#cps-11)
12. [실행 예제](#cps-12)
13. [상한 증명의 나머지](#cps-13)

<a id="cps-01" name="cps-01"></a>

## 1. 구문과 실행 중 값

명령 $c$는 슬롯의 참조를 읽고 다음 명령으로 제어를 넘긴다.
$\Gamma\vdash^{d}_{V} c$는 명령의 유도이고 $U\in\mathsf{Val}_{I,V}(t)$는 타입 $t$의 실행 중 값에 대한 판단이다.

### 구문

$$
\begin{aligned}
\text{기본 타입}\quad a,b &::= \bot \mid \mathsf{eqv}_s(u,v) \mid \mathsf{mem}(n,Y) \mid K(a) \mid \mathsf{proc}(a,b) \mid \mathsf{all}_s(F) \\
\text{슬롯 타입}\quad t &::= a \mid \mathsf{marker}(Y,r,D) \qquad M^{D}_{Y}=\mathsf{marker}(Y,r,D) \\
\text{명령}\quad c &::= \mathsf{call}(f,p,\vec x) \mid \mathsf{alloc}_t^e(\vec z,B,f.c) \mid \mathsf{allocBatch}^g(L,c) \\
&\phantom{{}::={}} \mid \mathsf{fresh}_D(Y,m.c_Y) \mid \mathsf{pack}_n(m,v,z.c) \mid \mathsf{unpack}_n(m,z,k) \\
&\phantom{{}::={}} \mid \mathsf{first}_Y(y,z.c_y) \mid \mathsf{next}_{R,x}(u,y,h,z.c_{y,h}).
\end{aligned}
$$

$I_s$는 구조 $I$에서 sort $s\in\{N,S\}$의 영역이다.
$u,v\in I_s$, $n,x,y\in I_N$, $Y\in I_S$이고 $F:I_s\to\mathsf{Ty}_r(I)$와 $D:I_N\to\mathsf{Ty}_r(I)$의 함숫값은 모두 행 $r$이다.
$L$은 유한한 할당 목록이다.
$f.c$와 $z.c$의 점은 뒤따르는 명령 $c$에서 새 슬롯을 바인딩한다.

### 실행 중 값의 정의

$I,V$를 고정한다.
Lean의 `Value I V t`를 $\mathsf{Val}(t)$로 쓰면, 이 가족은 모든 $t$에 걸쳐 생성자 $\mathsf{record}$ 하나로 귀납적으로 정의된다.
$i,\ell,g\in\mathbb N$은 각각 열 번호, 논리적 주소, 저장 등급의 상한이다.
$\Delta=[a_1,\cdots,a_m]$이고 $h$가 모든 $p\in\mathsf{Param}(t)$에 대해 $e_p\le g$임을 증명한다고 하자.

$$
\frac{(U_j\in\mathsf{Val}(a_j))_{1\le j\le m}\qquad\bigl(\mathsf{Args}(t,p)\mathbin{\mathtt{++}}\Delta\vdash^{e_p}_{V} B_p\bigr)_{p\in\mathsf{Param}(t)}}{\mathsf{record}_t(i,\ell,\Delta,\vec U,g,\,p\mapsto(e_p,B_p),\,h)\ \in\ \mathsf{Val}(t)} .
$$

왼쪽 전제는 저장할 자식값들을 준다.
오른쪽 전제는 나중에 실행할 명령을 준다.
$\mathsf{Param}(t)$는 허용된 호출 인덱스의 모임이고 $\mathsf{Args}(t,p)$는 그 호출에서 채울 슬롯들의 타입 목록이다.
$\mathbin{\mathtt{++}}$는 두 목록의 이어붙이기이다.
명령 문맥 $\Gamma$의 변수 $x:t$는 슬롯 위치이다.
현재 환경 $\rho$에서 $\rho(x)$는 참조이고 $\bar\rho(x)=(\rho(x)).\mathsf{value}$가 실제 레코드이다.

### 설치한 레코드의 네 가지 약기

각 등식에서 열 $i$와 주소 $\ell$을 고정한다.
첫째 줄에서는 위 규칙의 $\Delta,g,(e_p)_p,h$도 고정하고 $B=(B_p)_p$라 둔다.
$\varnothing$는 빈 정의역 위의 본문 함수이고 $h_\varnothing$는 그 등급 조건의 증거이다.

$$
\begin{aligned}
\mathsf{clos}_t^{i,\ell}(B,\vec U)&:=\mathsf{record}_t(i,\ell,\Delta,\vec U,g,\,p\mapsto(e_p,B_p),\,h),\\
\mathsf{key}_{r,D}^{i,\ell}(Y)&:=\mathsf{record}_{M^{D}_{Y}}(i,\ell,[],[],0,\varnothing,h_\varnothing),\\
\mathsf{tok}_n^{i,\ell}(M,W)&:=\mathsf{record}_{\mathsf{mem}(n,Y)}(i,\ell,[M^{D}_{Y},D(n)],[M,W],0,\varnothing,h_\varnothing),\\
\mathsf{receipt}_Y^{i,\ell}(y)&:=\mathsf{record}_{\mathsf{mem}(y,Y)}(i,\ell,[],[],0,\varnothing,h_\varnothing).
\end{aligned}
$$

위첨자 $i,\ell$이나 타입 인덱스를 생략한 약기는 문맥에 따라 서로 다른 주소의 레코드를 가리킬 수 있다.
$\mathsf{clos}$는 본문을 먼저, 포획값을 나중에 쓴다.
$\mathsf{alloc}_t^e$로 설치할 때에는 모든 $p$에 대해 $e_p=g=e$이고 $h$는 $e\le e$의 반사성이다.
$\mathsf{key}(Y)$의 $(r,D)$는 해당 열의 선언표에도 기록된다.
$\mathsf{tok}_n(M,W)$는 그 선언의 marker $M$과 증거 $W:D(n)$를 이 순서로 저장한다.
$\mathsf{receipt}_Y(y)$는 외부 이름 $Y$의 응답 기록이며 $y,Y$는 타입 인덱스이다.

### 예 · 자식이 없는 값과 자식이 둘인 값

$E=\mathsf{eqv}_N(0,0)$에서 $\mathsf{Param}(E)=\varnothing$이다.

$W=\mathsf{clos}_E(\varnothing,[])=\mathsf{record}_E(i,\ell,[],[],0,\varnothing,h_\varnothing)$를 등급 $0$으로 설치한다.
$D(n)=E$인 내부 선언의 marker를 $M=\mathsf{key}(Y)$라 하자.

$$
\begin{aligned}
\mathsf{tok}_0(M,W)&\in\mathsf{Val}(\mathsf{mem}(0,Y)) &\quad&\text{내부 선언에서 포장한 값, 자식 }[M,W],\\
\mathsf{receipt}_P(0)&\in\mathsf{Val}(\mathsf{mem}(0,P)) &\quad&\text{외부 이름 }P\text{에서 응답 }0\text{을 받은 값, 자식 }[].
\end{aligned}
$$

실행 상태의 `Valid` 조건은 내부 이름 $Y$의 멤버십 레코드에 그 선언의 marker와 증거 두 필드를 요구한다.
외부 이름 $P$의 수신증은 응답을 받은 단계에서 설치된다.

근거는 [값의 생성자](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredValue.lean#L26), [참조와 환경](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredValue.lean#L84), [레코드 설치](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredAllocation.lean#L60), [일반 할당과 세 특수 레코드](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredAllocation.lean#L86)이다.

<a id="cps-02" name="cps-02"></a>

## 2. 실행 상태의 배치, 선언표, 문맥, 환경

구조 $I$, 행 상한 $V$, 단사인 이름 공급원 $\nu:\mathbb N\to I_S$를 고정한다.
배치 $w$는 Lean의 `World`이며, 생성된 BMS 행렬 $A_w$, 열 번호를 논리적 주소에 대응시키는 함수 $\lambda_w:\mathbb N\to\mathbb N$, 활성 열 번호 $q_w$, 그리고 $q_w$가 행렬 안에 있다는 증명을 담는다.
필드 이름으로 쓰면 $A_w=w.\mathsf{matrix}$, $\lambda_w=w.\mathsf{labels}$, $q_w=w.\mathsf{active}$이다. 주소의 초기값과 복사식은 [제8절](#cps-08)에 있다.
$M_w$는 $A_w$의 실제 열 목록이고, $q_w$는 $0$부터 세는 그 목록의 인덱스이다.
현재 명령 $(d,c)$의 코드 $c:\mathsf{Code}_{I,V}(\Gamma,d)$와 환경 $\rho\in\mathsf{Env}_{\nu,T,w,q_w}(\Gamma)$는 문맥 $\Gamma$를 공유한다.

$$
\langle w,T,\rho\mid c\rangle_{\Gamma}\hookrightarrow\langle w',T',\rho'\mid c'\rangle_{\Gamma'}.
$$

오른쪽의 $\rho'$는 새 배치 $w'$의 활성 열 $q_{w'}$에서 쓸 수 있는 참조들을 준다.
상태의 다른 필드와 이 화살표의 정의는 [제4절](#cps-04)에 있다.
$\Gamma$에서 $h$번째 슬롯의 타입을 읽고, $\rho$에서 같은 슬롯의 참조를 읽는다.
예를 들어 $\Gamma=[m:M^{D}_{Y},z:\mathsf{mem}(n,Y),k:K(D(n))]$이면 세 슬롯이 가리키는 실행 중 값은 순서대로 marker, 토큰, continuation이다.

### 선언표 $T$ · 열 번호 $i$에서 집합 선언 하나를 찾는다

$T$는 열 번호에서 집합 선언 자료로 가는 부분함수이다.
Lean은 이를 $T:\mathbb N\to\mathsf{Option}(\mathsf{Recipe}(I))$로 쓴다.
임의의 $X$에 대해 $\mathsf{Option}(X)=\{\mathsf{none}\}\sqcup\{\mathsf{some}(x)\mid x\in X\}$이다.
$T(i)=\mathsf{none}$이면 열 $i$에 집합 선언이 없고, $T(i)=\mathsf{some}(\delta)$이면 내부 이름 $Y_i=\nu(i+1)$의 선언 자료가 $\delta$이다.

$\mathsf{Recipe}(I)$의 원소는 세 자료를 모은 $\delta=(\Xi,\varphi,\eta)$이다.
$\Xi=[s_1,\cdots,s_h]$는 매개변수 $u_1,\cdots,u_h$의 sort 목록이고, $\varphi(n,u_1,\cdots,u_h)$는 구별된 수 변수 $n$을 하나 더 허용하는 원래 언어의 공식이다.
$\eta$는 원래 공식의 각 자유 매개변수 $u_l$에 값 $\eta(u_l)\in I_{s_l}$를 주고, $\rho$는 현재 명령의 각 슬롯에 참조를 준다.
$n$은 열어 두었다가 $b\in I_N$를 넣으며, 이때 확장한 할당을 $\eta[b]$로 쓴다.

$$
\mathsf{family}(\delta)=(r,D),\qquad r=\operatorname{rank}(\varphi),\qquad D(b)=\mathsf{readTy}(\varphi,\eta[b]).
$$

예를 들어 식 $n=u$와 할당 $\eta(u)=3$을 함께 저장하면 $D(b)=\mathsf{eqv}_N(b,3)$이다.
같은 식에 $u=5$를 지정한 것은 별개의 선언 자료이다.
원자식은 한 가지 예다.
$\varphi$는 집합 양화사가 있는 $\forall X\,\exists Z\,\psi(n,X,Z)$ 꼴의 공식도 될 수 있다.
이 comprehension 공리에서 명령을 생성할 때에는 $\varphi$의 등급에 맞게 상한 $V$를 잡는다. 모든 연결사와 양화사의 번역은 [제9절](#cps-09)에 있다.

### 두 전이에서 선언표를 어떻게 쓰는가

**새 선언 $\mathsf{fresh}_D(Y,m.c_Y)$.**
같은 $D$에 여러 원천이 가능하여, 실행기는 `SourcedWith`의 존재 증명에서 $\mathsf{family}(\delta)=(r,D)$인 $\delta$ 하나를 택한다.
$\eta$에 쓰인 내부 이름들의 열보다 뒤에 있는 빈 설치 열 $i$를 확보한다.

$$
T'=T[i\mapsto\delta],\qquad \Gamma'=(m\!:\!M^{D}_{Y_i})::\Gamma,\qquad \rho'=\rho[m\mapsto \mathsf{key}(Y_i)],\qquad c'=c_{Y_i}.
$$

**토큰 열기 $\mathsf{unpack}_n(m,z,k)$.**
$i$는 $\bar\rho(m)$의 선언 열이고 $j$는 전이 직전의 활성 열이다.
호출자가 준 marker의 가족을 $(r,D)$, 토큰 안의 marker의 가족을 $(s,E)$라고 하자.
두 marker는 같은 이름 $Y$를 가지므로 $\nu$의 단사성에 의해 같은 열 $i$를 가리킨다.
$T(i)$에는 선언이 하나뿐이므로 $(s,E)=(r,D)$이다.
이것이 토큰의 둘째 자식 $W$를 $D(n)$의 값으로 읽을 수 있는 이유이다.

$T'$는 $j$ 미만의 항목을 보존하고 $[i,j)$의 선언들을 재명명하여 $[j,2j-i)$에 복사한다.
이름 순열을 $\pi$라 하면 $W$의 복사본 $\widehat W$의 타입은 우선 $\pi_*D(n)$이다.
$T(i)$의 공식 $\varphi$에 대한 귀납법으로, 이름 순열이 $\eta$의 자유 집합 매개변수 값을 모두 고정하면 $D(n)$도 고정함을 보인다.
그 값들은 외부 이름이거나 $i$보다 앞선 열의 이름이므로 $\pi$가 모두 고정한다.
따라서 $\pi_*D(n)=D(n)$이고, 원래 continuation $k$에 $\widehat W$를 보낼 수 있다.

$$
\Gamma'=[\kappa:K(D(n)),a:D(n)],\qquad \rho'=[\kappa\mapsto\bar\rho(k),a\mapsto\widehat W],\qquad c'=\mathsf{call}(\kappa,\star,[a]).
$$

두 식의 $\rho'$는 참조가 가리키는 값을 써서 표시했다.
설치할 열 $i$, 선언 자료 $\delta$, 복사 전의 활성 열 $j$는 실행기에서 정한다.
두 명령의 응답 타입은 모두 한 원소 타입 `Unit`이다.
$\mathsf{first}$의 $y$와 $\mathsf{next}$의 $(y,h)$는 외부 응답을 표시한다.

**주.** 실행 상태에 원천 공식을 담는 선언표 $T$가 있다는 점은 부자연스럽게 느껴질 수 있으며, 이를 생략할 여지가 있다.

Lean의 [상태](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredTransfers.lean#L31), [선언 자료](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDeclarationHistory.lean#L19), [선언의 유일성](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDeclarationHistory.lean#L44), [comprehension의 원천 공식](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicComprehensionLeaf.lean#L140), [원천 조건](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceTree.lean#L42), [선언 자료 선택](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicLinkedExecution.lean#L55), [설치 열](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledDispatch.lean#L92), [토큰의 가족 확인](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredLookup.lean#L28), [복사 후 타입](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredTransfers.lean#L119), [응답 타입](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicLinkedExecution.lean#L31).

<a id="cps-03" name="cps-03"></a>

## 3. 환경 $\rho$에서 슬롯 하나를 읽는 법

문맥 $\Gamma=[x_0:t_0,\cdots,x_{m-1}:t_{m-1}]$에서 $x_h$는 $h$번째 슬롯에 붙인 이름이다.
환경 $\rho$는 각 $x_h:t_h$에 참조 $\rho(x_h)=(U_h,v_h,e_h)$를 할당한다.
명령에서 쓰는 값은 첫 성분 $\bar\rho(x_h)=U_h$이다.
따라서 $x_h\mapsto U_h$는 보통의 변수 할당으로 읽을 수 있다.
BMS 행렬을 갖춘 실행기에서는 여기에 그 값의 유효성 증명 $v_h$와 지금의 열에서 그 값을 참조할 수 있다는 증명 $e_h$가 붙는다.

### 값 레코드와 두 가지 번호

$\mathsf{Val}_{I,V}(t)$의 원소 $U$는 생성자 $\mathsf{record}_t$로 만든 실행 중 값이다.
레코드 $U=\mathsf{record}_t(i,\ell,\Delta,\vec U,g,p\mapsto(e_p,B_p),h_g)$는 열 번호 $i$, 논리적 주소 $\ell$, 자식의 타입 목록 $\Delta$와 값들 $\vec U$, 저장 등급 $g$, 호출별 본문 $B_p$와 그 등급 $e_p$, 모든 $e_p\le g$의 증명 $h_g$를 한데 담는다.
closure, marker, 토큰, 수신증은 이 레코드의 구체적인 예이다.
$\operatorname{col}(\mathsf{record}_t(i,\ell,\Delta,\vec U,g,p\mapsto(e_p,B_p),h_g)):=i$로 정의한다.
이 첫 필드는 $0$부터 세는 열의 **번호**이고, 실제 열 $M_w[i]$는 각 행의 성분을 담은 자연수 목록이다.
$w.\mathsf{labels}(i)$는 그 열에 붙인 논리적 주소이다.
생성자는 임의의 자연수 $i$를 받을 수 있고, 참조에 붙는 선조 조건은 $i$가 실제 행렬 안에 있음을 보장한다.

### 행 $r$에서의 엄격한 선조 관계 $i\prec^w_r q$

$P_r^w(q)$를 행 $r$에서 열 $q$의 바로 위 부모 열 번호라 하자.
$i\prec^w_r q$는 $q$에서 출발해 $P_r^w$를 한 번 이상 적용하면 $i$에 도달한다는 뜻이다.
행 $0$의 부모는 $q$보다 왼쪽에서 그 행의 수가 더 작은 열 중 가장 오른쪽 열이다.
행 $r+1$에서는 후보를 $q$의 엄격한 $r$-선조로 제한하고 행 $r+1$의 수를 비교한다.
후보가 없으면 그 행의 부모가 없다.

| 열 번호 $j$ | $0$ | $1$ | $2$ | $3$ |
| --- | --- | --- | --- | --- |
| 행 $0$의 수 | $0$ | $1$ | $2$ | $2$ |
| 부모 $P_0^w(j)$ | 없음 | $0$ | $1$ | $1$ |

이 예에서 $q=3$이면 부모를 따라 $3,1,0$ 순서로 방문한다.
따라서 $1\prec^w_0 3$, $0\prec^w_0 3$이고 $2\not\prec^w_0 3$이다.

### 레코드의 유효성 $\mathsf{Valid}$와 참조 $\mathsf{Ref}$

위 레코드에서 $\Delta=[a_1,\cdots,a_b]$이고 $U_j$의 타입이 $a_j$라 하자.
$|a|$는 타입 $a$의 행 번호이다.
예를 들어 $|\mathsf{eqv}_s(u,v)|=0$이고 $|\mathsf{marker}(Y,r,D)|=r+2$이다.
$\mathsf{Valid}$는 자식값에 대한 귀납적 술어이며, 그 유일한 도입 규칙은 다음과 같다.

$$
\frac{w.\mathsf{labels}(i)=\ell\quad \mathsf{Shape}_{\nu,T}(t,i,\Delta)\quad \bigl(\mathsf{Valid}_{\nu,T,w}(U_j)\ \land\ \operatorname{col}(U_j)\prec^w_{|a_j|}i\bigr)_{1\le j\le b}}{\mathsf{Valid}_{\nu,T,w}(U)} .
$$

$\mathsf{Shape}$는 다음 세 경우로 정의한다.

**Marker.** $t=\mathsf{marker}(Y,r,D)$이면 $Y=\nu(i+1)$이고, $T(i)=\mathsf{some}(\delta)$인 어떤 $\delta$에 대해 $\mathsf{family}(\delta)=(r,D)$이다.

**멤버십.** $t=\mathsf{mem}(n,Y)$이면 $Y$가 외부 이름이거나, 어떤 가족 $(s,E)$에 대해 $\Delta=[\mathsf{marker}(Y,s,E),E(n)]$이다.
외부 이름은 모든 $j$에 대해 $Y\ne\nu(j+1)$인 이름이다.

**나머지 기본 타입.** $\bot,\mathsf{eqv},K,\mathsf{proc},\mathsf{all}$에서는 $\mathsf{Shape}$가 항상 참이다.

$\mathsf{Ref}_{\nu,T,w,q}(t)$의 원소는 $U\in\mathsf{Val}_{I,V}(t)$, $v:\mathsf{Valid}_{\nu,T,w}(U)$, $e:\operatorname{col}(U)\prec^w_{|t|}q$의 세 자료 $(U,v,e)$이다.
$v$의 선조 조건에서는 레코드의 열 $i$에서 각 자식 타입의 행을 따라 그 자식의 열에 닿아야 한다.
$e$에서는 $q$에서 타입 $t$의 행을 따라 $i$에 닿아야 한다.
현재 환경에서는 $q=q_w$이다.

$$
\rho\in\mathsf{Env}_{\nu,T,w,q}(\Gamma)=\prod_{t\in\mathsf{Tag}(I)}\bigl(\mathsf{Var}(\Gamma,t)\to\mathsf{Ref}_{\nu,T,w,q}(t)\bigr)\ \cong\ \prod_{h<m}\mathsf{Ref}_{\nu,T,w,q}(t_h).
$$

여기서 $\mathsf{Var}(\Gamma,t)=\{h<m\mid t_h=t\}$이다.

### 예 · 슬롯 번호 $0$, 레코드의 열 번호 $1$, 활성 열 번호 $3$

$\Gamma=[x:\mathsf{eqv}_N(0,0)]$이고 위 표에서 $q=3$, $w.\mathsf{labels}(1)=17$이라고 하자.
열 $1$, 주소 $17$에 자식과 호출 본문이 없는 등급 $0$의 등식 레코드 $U$를 둔다.
$\mathsf{Shape}$는 참이고 검사할 자식이 없으므로 주소 일치에서 $v:\mathsf{Valid}_{\nu,T,w}(U)$를 얻는다.
등식 타입의 행은 $0$이고 $P_0^w(3)=1$이므로 $e:1\prec^w_0 3$을 얻는다.
$\rho(x)=(U,v,e)$로 정하면 이것이 이 한 슬롯 문맥의 한 환경이다.
열 $2$에 같은 타입의 유효한 레코드가 있어도 $2\not\prec^w_0 3$이므로 여기서는 $x$에 할당할 수 없다.

Lean의 [슬롯](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicCode.lean#L5), [타입의 행](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDescriptor.lean#L17), [레코드와 열 번호](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredValue.lean#L26), [배치](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicGeometry.lean#L16), [부모와 선조](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/Reference.lean#L194), [형태와 유효성](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredValue.lean#L55), [참조와 환경](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredValue.lean#L84).

<a id="cps-04" name="cps-04"></a>

## 4. Lean에서 실행 한 단계가 의미하는 것

### 실행 상태의 모든 필드

Lean의 `State`를 필드 순서대로 쓰면 다음과 같다.

$$
s=(w,T,\tau,\Gamma,(d,c),\rho,F,h_F,a_\ast).
$$

$w$는 배치이고 $T$는 선언표이다.
$\tau\in\mathsf{Prefix}_{\nu}(T)$는 빈 표에서 시작해 기존 표를 유지하거나, 선언을 설치하거나, 구간을 복사하여 $T$에 이른 이력이다.
$(d,c)$는 등급 $d$인 현재 명령이고 $\rho$는 $\Gamma$의 슬롯을 배치 $w$에서 해석한다.
$F\in\mathbb N$은 현재의 지역 연료, $h_F$는 $d\le F$의 증명, $a_\ast\in\mathbb N$은 다음 레코드에 줄 논리적 주소이다.
명령별 식에서는 $\langle w,T,\rho\mid c\rangle_{\Gamma}$로 줄여 쓰고, 새 연료와 주소를 각 식 아래에 명시한다.
이 식을 더 줄여 $\langle T,\rho\mid c\rangle$로 적어도 $\rho$의 타입은 여전히 $w$와 그 활성 열에 의존한다.
$\mathsf{fresh}$는 이력 $\tau$에 새 선언을, $\mathsf{unpack}$은 해당 구간의 복사를, 나머지 여섯 명령은 표 유지 기록을 덧붙인다.
$h'_F$는 후속 명령의 등급 $d'$와 새 연료 $F'$에 대해 $d'\le F'$를 증명한다.

### 한 명령과 BMS 전개 횟수

$A'\mathrel{\triangleleft_{\mathrm{BM4}}^{+}} A$는 생성된 행렬들에 대한 Lean의 `GeneratedStrictDescent`이다.
즉 $k\ge1$인 유한열 $A=A_0,A_1,\cdots,A_k=A'$가 있어서, 각 $A_{j+1}$은 $A_j$를 어떤 인덱스로 BM4 전개한 결과이며 $A_{j+1}\ne A_j$이다.
Lean의 `Step`은 출력 상태 $s'$와 다음 세 조건의 증명을 담는다.

$$
A_{w'}\mathrel{\triangleleft_{\mathrm{BM4}}^{+}} A_w,\qquad q_w\le q_{w'},\qquad \forall i<q_w\ \forall\delta\ \bigl(T(i)=\mathsf{some}(\delta)\ \Rightarrow\ T'(i)=\mathsf{some}(\delta)\bigr).
$$

첫 조건은 행렬 전체에 대한 하강이고, 둘째는 활성 열 **번호**에 대한 부등식이다.
셋째 조건은 이전 활성 열 앞에서 이미 채워진 선언들을 보존한다.

### 어느 후속 상태로 가는가

실제 실행기 `fetch`에 들어가는 $S$는 $s$에 추가 자료를 붙인 `Linked` 상태이다.
여기에는 연료에 해당하는 행 $H$의 선조 사슬, 저장된 값들의 등급을 뒷받침하는 자료, 명령과 저장된 본문의 원천 조건이 들어 있다.
위 행렬 하강의 정초성 증명을 $h_{\mathrm{wf}}$, 부등식 $V<H$의 증명을 $h_H$, 지정된 집합 이름 $P$의 외부성 증명을 $h_P$라고 하자.
허용되는 응답의 타입을 $\mathsf{Answer}(c)$라고 하면 원래 실행열의 한 단계는 다음 식이다.

$$
E=\mathsf{fetch}(h_{\mathrm{wf}},h_H,h_P,S),\qquad S\xrightarrow{\alpha}E.\mathsf{resume}(\alpha)\quad(\alpha\in\mathsf{Answer}(c)).
$$

$E$는 다음 배치 $w'$와 하강 증명을 먼저 주며, 모든 응답 $\alpha$가 같은 배치 $w'$에서 이어진다.
여섯 내부 명령은 $\mathsf{Answer}(c)=\{\star\}$이고, $\mathsf{first}$와 $\mathsf{next}$는 [제6절](#cps-06)에 적힌 응답을 쓴다.
아래 규칙들의 무표지 화살표는 유일한 응답 $\star$를 뜻한다.

### 호출에서 행렬이 어떻게 바뀌는가

호출은 활성 열 오른쪽의 열들을 인덱스 $0$의 전개로 잘라 준비한 행렬을 사용한다.
활성 열의 부모가 존재하는 가장 높은 행과 그 부모 열이 목표 행과 목표 열에 일치하면, 이 행렬에 저장 등급 $g$에 따른 인덱스 $g+2$로 BM4 전개를 한다.
목표가 아직 드러나지 않았을 때에는 현재 부모에서 저장 등급 $0$의 준비 전개를 하고 이 과정을 반복한다.
Lean은 이 유한한 전개열의 존재를 행렬 하강에 대한 정초 귀납법으로 보인다.

[제3절](#cps-03)의 행렬을 써서 호출의 기하 부분인 `callFromEdge`만 계산해 보자.
입력은 배치 $w$와 그 활성 열 $q_w=3$, 행 $0$의 선조 증명 $1\prec^w_0 3$, 저장 등급 $g=0$이다.
열 $3$의 $0$행 부모가 바로 $1$이고 이 행이 가장 높으므로 준비를 위한 추가 호출 없이 해당 열에서 전개한다.

$$
M_w=(0,1,2,\mathbf{2}),\qquad M_{w'}=\operatorname{expand}(M_w,2)=(0,1,2,\mathbf{1},2,1,2),\qquad q_{w'}=3 .
$$

괄호 안의 각 수는 열 하나이며 굵게 인쇄한 성분은 활성 열이다.
BM4는 마지막 열을 자르고 열 $1,2$의 블록 $(1,2)$를 세 번 둔다.
열 번호 $3$은 그대로이고, 그 열의 성분은 $2$에서 $1$로 바뀌며, 행렬 전체는 한 번 엄격히 하강한다. 이때 $\lambda_{w'}(3)=\lambda_w(1)$이다([제8절](#cps-08)).

Lean의 [배치](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicGeometry.lean#L16), [상태와 전이 자료](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredTransfers.lean#L31), [생성 행렬의 하강](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/WellFoundedness.lean#L28), [배치 조건](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledExecution.lean#L26), [실행기와 후속 배치](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicLinkedExecution.lean#L26), [실행열](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicLinkedExecution.lean#L77), [호출의 준비와 정초 귀납](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicExpose.lean#L56), [호출의 전개 인덱스](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/OpenRowInvocation.lean#L11), [BM4 전개](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/Reference.lean#L249).

<a id="cps-05" name="cps-05"></a>

## 5. 한 단계 평가 · 할당과 호출

식의 왼쪽에서는 $q_w$에서, 오른쪽에서는 $q_{w'}$에서 환경을 읽는다.
오른쪽 환경 $\rho[z\mapsto U]$는 새 슬롯 $z$의 값이 $U$이고 기존 슬롯의 값은 $\bar\rho$와 같다는 표기이다.
각 슬롯이 새 배치의 유효한 참조라는 증명도 실행기가 구성한다.

### 레코드 하나를 설치할 때의 배치

$\mathsf{alloc},\mathsf{fresh},\mathsf{pack},\mathsf{first},\mathsf{next}$에서는 먼저 `prepareOne`이 입력 배치 $w$에서 한 칸을 예약한 배치 $u$를 얻는다.
$i$는 예약한 열이고, $q_u$는 이 배치의 활성 열이다.
예약 자료는 필요한 행에서 $i\prec^u_r q_u$임을 보장한다.
원래 상태의 다음 주소가 $a_\ast$이면 설치 직후의 배치는 다음과 같다.

$$
A_u\mathrel{\triangleleft_{\mathrm{BM4}}^{+}} A_w,\qquad A_{w'}=\operatorname{expand}(A_u,0),\qquad \lambda_{w'}=\lambda_u[i\mapsto a_\ast],\qquad q_{w'}=q_u .
$$

설치 연산은 준비된 행렬에 인덱스 $0$으로 한 번 전개한다.
새 레코드의 첫째 필드는 $i$, 둘째 필드는 $a_\ast$이다.
준비에 지정하는 열 번호 하한은 보통 $0$이며, $\mathsf{fresh}$에 쓰는 하한은 [제6절](#cps-06)에 적었다.

### 단일 할당 $\mathsf{alloc}$

$\Gamma_f=(f:t)::\Gamma$이고 $U=\mathsf{clos}_t^{i,a_\ast}(B,\bar\rho(\vec z))$라 두자.
$w'$는 위의 설치를 행 $r=|t|$에 대해 수행한 배치이다.

$$
\langle w,T,\rho\mid \mathsf{alloc}_t^e(\vec z,B,f.c)\rangle_{\Gamma}\hookrightarrow\langle w',T,\rho[f\mapsto U]\mid c\rangle_{\Gamma_f}.
$$

포획할 슬롯들의 값을 $U$에 저장한다.
새 연료는 $F-1$이고 다음 주소는 $a_\ast+1$이다.

### 호출 $\mathsf{call}$

$\rho(f)=(U,v,e_f)$이고 $U=\mathsf{clos}_t(B,\vec U)$라 하자.
$g$는 $U$의 저장 등급이고 $(d_p,B_p)$는 호출 인덱스 $p$에 저장한 본문이다.
$w'$는 `callFromEdge`가 입력 배치 $w$, 선조 증명 $e_f$, 저장 등급 $g$로부터 돌려주는 배치이다.
$\Delta$를 $U$의 포획 타입 목록이라 하고 $\Gamma_B=\mathsf{Args}(t,p)\mathbin{\mathtt{++}}\Delta$라 두면 다음과 같다.

$$
\langle w,T,\rho\mid \mathsf{call}(f,p,\vec x)\rangle_{\Gamma}\hookrightarrow\langle w',T,\bar\rho(\vec x)\mathbin{\mathtt{++}}\vec U\mid B_p\rangle_{\Gamma_B}.
$$

활성 열 번호는 $q_{w'}=q_w$이고 행렬은 $A_{w'}\mathrel{\triangleleft_{\mathrm{BM4}}^{+}} A_w$이다.
실제 인자와 포획값이 새 활성 열에서 각각의 행으로 참조된다.
새 연료는 $g$이며 $d_p\le g$는 $U$가 보관한 증명이다.
다음 주소는 $a_\ast$이다.

### 일괄 할당 $\mathsf{allocBatch}$

$L$의 길이를 $m$이라 하자.
`fork`로 $g+1$의 연료 사슬을 사용하여 $m$개 열을 예약한 배치 $u$를 얻고, 그 뒤 `Batch.execute`가 항목 순서로 설치한 마지막 배치를 $w'$라 한다.
각 항목은 자기 직전의 환경에서 포획값을 읽으며 $a_\ast,a_\ast+1,\cdots,a_\ast+m-1$을 순서대로 주소로 쓴다.
항목 $j$에서 $\Gamma_{j+1}=(f_j:t_j)::\Gamma_j$이고 새 슬롯에는 본문 $B_j$와 포획값 $\overline{\rho_j}(\vec z_j)$를 저장한다.

$$
\langle w,T,\rho\mid \mathsf{allocBatch}^g(L,c)\rangle_{\Gamma}\hookrightarrow\langle w',T,\rho_m\mid c\rangle_{\Gamma_m}.
$$

$\Gamma_m,\rho_m$은 할당 후의 문맥과 환경이다.
새 연료는 $g$이고 다음 주소는 $a_\ast+m$이다.
$m=0$이면 $\Gamma_m=\Gamma$이고 슬롯들의 값도 같지만, 준비에서 이미 $A_u\mathrel{\triangleleft_{\mathrm{BM4}}^{+}} A_w$이고 $w'=u$이다.

### 두 단계의 예

$\bar\rho(v)=W:b$, $\bar\rho(k)=J:K(b)$이고 $B_\star=\mathsf{call}(j,\star,[x])$라 하자.
$C=\mathsf{call}(f,\star,[v])$, $\Gamma_f=(f:K(b))::\Gamma$, $\Delta_B=[x:b,j:K(b)]$라 둔다.
첫 단계에서는 $J$를 포획한 $U=\mathsf{clos}_{K(b)}(B,[J])$를 설치하고, 둘째 단계에서는 $W$를 인자로 하여 그 본문에 진입한다.

$$
\begin{aligned}
\langle w_0,T,\rho\mid \mathsf{alloc}_{K(b)}^0([k],B,f.C)\rangle_{\Gamma} &\hookrightarrow \langle w_1,T,\rho[f\mapsto U]\mid C\rangle_{\Gamma_f}\\
&\hookrightarrow \langle w_2,T,[x\mapsto W,j\mapsto J]\mid \mathsf{call}(j,\star,[x])\rangle_{\Delta_B}.
\end{aligned}
$$

두 행렬 변화는 $A_{w_2}\mathrel{\triangleleft_{\mathrm{BM4}}^{+}} A_{w_1}\mathrel{\triangleleft_{\mathrm{BM4}}^{+}} A_{w_0}$이고 둘째 단계에서 $q_{w_2}=q_{w_1}$이다.

Lean의 [준비와 명령별 분기](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledDispatch.lean#L60), [설치의 행렬과 주소](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicAllocation.lean#L39), [단일 할당](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredExecution.lean#L34), [호출 배치](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicExpose.lean#L89), [호출 환경](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredTransfers.lean#L58), [일괄 할당](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenBatch.lean#L37), [빈 목록과 순차 설치](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFuelAllocation.lean#L221).

<a id="cps-06" name="cps-06"></a>

## 6. 한 단계 평가 · 집합과 외부 응답

### 새 선언 $\mathsf{fresh}$와 포장 $\mathsf{pack}$

$\mathsf{fresh}_D$는 원천 조건에서 $\mathsf{family}(\delta)=(r,D)$인 선언 $\delta=(\Xi,\varphi,\eta)$를 택한다.
하한은 $\mathsf{sourceWidth}(\tau,\eta,[])$로 잡는다. 하한, 예약, 선택 증거의 정의는 [제10절](#cps-10)–[제12절](#cps-12)에 있다.
이에 따라 [제5절](#cps-05)의 준비 과정이 확보한 빈 열 $i$는 $\eta$에 쓰인 모든 내부 이름의 열보다 뒤에 있다.
$w'$는 행 $r+2$에서 설치한 배치이고 $Y_i=\nu(i+1)$이다.
$M=\mathsf{key}^{i,a_\ast}_{r,D}(Y_i)$, $\Gamma_m=(m:M^{D}_{Y_i})::\Gamma$라 쓰자.

$$
\langle w,T,\rho\mid \mathsf{fresh}_D(Y,m.c_Y)\rangle_{\Gamma}\hookrightarrow\langle w',T[i\mapsto\delta],\rho[m\mapsto M]\mid c_{Y_i}\rangle_{\Gamma_m}.
$$

$\mathsf{pack}_n$에서는 $w'$가 행 $0$에서 설치한 배치이다.
새 토큰은 $Z=\mathsf{tok}_n^{i,a_\ast}(\bar\rho(m),\bar\rho(v))$이고 $\Gamma_z=(z:\mathsf{mem}(n,Y))::\Gamma$이다.

$$
\langle w,T,\rho\mid \mathsf{pack}_n(m,v,z.c)\rangle_{\Gamma}\hookrightarrow\langle w',T,\rho[z\mapsto Z]\mid c\rangle_{\Gamma_z}.
$$

두 명령 모두 $F'=F-1$, $a_\ast'=a_\ast+1$이다.

### 토큰 열기 $\mathsf{unpack}$

$i$를 marker $m$의 열, $\zeta$를 토큰 $z$의 열, $j=q_w$를 입력 배치의 활성 열이라 하자.
두 참조와 토큰의 자식 관계에서 $i<\zeta<j$를 얻는다.
`fromEdge`가 marker의 선조 증명과 이 배치에서 출발하여 $w'$와 복사 위치를 구성한다.
목표 marker가 드러난 뒤 활성 열 $j$ 오른쪽을 잘라 준비한 행렬을 $\widetilde A$라고 하자.
`fromRoute`의 구체적인 구성에서 `openToken`은 등급 $0$을 전달하고 `atPivot`은 여기에 $1$을 더하므로 $A_{w'}=\operatorname{expand}(\widetilde A,3)$이다.
마지막 전개의 복사 구간은 $[i,j)$이고 길이는 $b=j-i$이다.
새 활성 열은 토큰의 복사 위치 $q_{w'}=\zeta+b$이다. 이 활성 열 등식은 `Opened`의 명세에도 포함된 재배치 식에서 따른다.

토큰의 둘째 자식 $W:D(n)$에서 $D$가 호출자가 기대한 가족이라는 것은 [제2절](#cps-02)의 선언 유일성으로 따른다.
이름 순열 $\pi$는 $i\le l<j$에 대해 $Y_l$과 $Y_{l+b}$를 교환한다.
$\widehat W$는 $W$의 본문과 자식들에 이 재명명을 적용하고 해당 구간의 열 번호를 $b$만큼 옮긴 값이다.
$T'$는 $l<j$에서 $T(l)$를 보존하고, $i\le l<j$에서 $T'(l+b)=\pi_*T(l)$로 두며, $l\ge j+b$에서는 비어 있다.
여기서 $\pi_*$는 선언의 할당을 재명명하고 빈 항목을 빈 항목으로 보낸다.
$\Gamma_o=[\kappa:K(D(n)),a:D(n)]$, $\rho_o=[\kappa\mapsto\bar\rho(k),a\mapsto\widehat W]$이면 다음과 같다.

$$
\langle w,T,\rho\mid \mathsf{unpack}_n(m,z,k)\rangle_{\Gamma}\hookrightarrow\langle w',T',\rho_o\mid \mathsf{call}(\kappa,\star,[a])\rangle_{\Gamma_o}.
$$

복사 후에도 $\widehat W$의 타입은 $D(n)$이다.
새 연료는 $0$이고 다음 주소는 $a_\ast$이다.
오른쪽에 적힌 $\mathsf{call}$은 다음 단계에서 실행한다.

### 수신증을 설치하는 $\mathsf{first}$와 $\mathsf{next}$

$P$를 지정된 외부 이름이라 하자.
`prepare`는 응답을 받기 전에 행 $0$에서 수신증을 설치할 열 $i$와 배치 $w'$를 정한다.
이것은 [제5절](#cps-05)의 한 칸 준비와 설치를 사용한다.
각 응답 $y$에 대해 $U_y=\mathsf{receipt}_P^{i,a_\ast}(y)$, $\Gamma_y=(z:\mathsf{mem}(y,P))::\Gamma$, $\rho_y=\rho[z\mapsto U_y]$라 두자.

$$
\begin{aligned}
\langle w,T,\rho\mid \mathsf{first}_P(y,z.c_y)\rangle_{\Gamma} &\xrightarrow{y}\langle w',T,\rho_y\mid c_y\rangle_{\Gamma_y},\\
\langle w,T,\rho\mid \mathsf{next}_{R,x}(u,y,h,z.c_{y,h})\rangle_{\Gamma} &\xrightarrow{(y,h)}\langle w',T,\rho_y\mid c_{y,h}\rangle_{\Gamma_y}.
\end{aligned}
$$

$\mathsf{first}$의 응답은 $y\in I_N$이다.
$\mathsf{next}$는 기존 슬롯 $u:\mathsf{mem}(x,P)$를 요구하며, 응답은 $y\in I_N$와 $h:R(y,x)$의 쌍이다.
$h$는 후속 분기를 고르는 데 쓰이고 수신증의 자식은 0개이다.
가능한 응답이 비어 있으면 그 상태에서 계속되는 실행 단계도 없다.
두 규칙 모두 새 연료는 선택한 분기 코드의 등급이고, 다음 주소는 $a_\ast+1$이다.

규칙표 형식은 [Dreyer, Neis, Birkedal (2012), 그림 1, 482쪽](https://people.mpi-sws.org/~dreyer/papers/stslr/journal.pdf#page=6)을 따른다.
Lean의 [포장과 선언](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredExecution.lean#L38), [열기](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredTransfers.lean#L94), [최종 전개와 새 활성 열](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicUnpackGeometry.lean#L67), [이름 교환](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicCopyNames.lean#L201), [선언표 복사](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDeclarationHistory.lean#L79), [공통 배치 준비](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledReply.lean#L48), [응답 후 분기](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledReply.lean#L74)를 대조했다.

<a id="cps-07" name="cps-07"></a>

## 7. 참조의 타입과 명령의 도입 규칙

$\Gamma\vdash^{d}_{V} c$는 `c : Code I V Γ d`에 해당한다.
증명론적으로 $c$를 빈 우변을 갖는 시퀀트의 증거로 읽는다.
$V$는 코드 전체의 타입 행 상한이고 $d$는 해당 명령의 구성 등급이다.

### 참조 $t$의 호출 규약

| 슬롯 타입 $t$ | 행 $\lvert t\rvert$ | 외부 인자 $p:\mathsf{Param}(t)$ | 참조 슬롯 $\mathsf{Args}(t,p)$ |
| --- | --- | --- | --- |
| $\bot$ | $0$ | $\star$ | $[\,]$ |
| $\mathsf{eqv}_s(u,v)$ | $0$ | $p:\mathsf{PLift}(u\ne v)$ | $[\,]$ |
| $\mathsf{mem}(n,Y)$ | $0$ | $\varnothing$ | 해당하는 $p$ 없음 |
| $K(a)$ | $\lvert a\rvert+1$ | $\star$ | $[a]$ |
| $\mathsf{proc}(a,b)$ | $\max(\lvert a\rvert,\lvert b\rvert+1)+1$ | $\star$ | $[a,K(b)]$ |
| $\mathsf{all}_s(F)$ | $r+2$ | $p\in I_s$ | $[K(F(p))]$ |
| $M^{D}_{Y}$ | $r+2$ | $\varnothing$ | 해당하는 $p$ 없음 |

$\star$는 한 원소 타입의 유일한 값이다.
$\mathsf{PLift}(u\ne v)$의 원소는 메타이론에서 $u\ne v$를 증명하는 증거를 감싼 것이다.
$[\,]$는 호출할 때 참조를 보내지 않는다는 뜻이다.
$\mathsf{Ord}(t)$는 $t$의 바깥 생성자가 $\bot,\mathsf{eqv},K,\mathsf{proc},\mathsf{all}$ 가운데 하나라는 조건이다.

### 문맥과 타이핑 · $\Gamma\vdash^{d}_{V} c$

$\Gamma::=[\,]\mid(x:t)::\Gamma$이고 $\Gamma(x)=t$는 지정한 슬롯의 타입을 읽는다.
$\Gamma(\vec x)=\Delta$는 $\vec x$가 $\Delta$ 순서대로 알맞은 타입의 슬롯을 고른다는 뜻이다.
아래에서 $A_p=\mathsf{Args}(t,p)$이고 $B_p$에 요구하는 전제는 모든 $p:\mathsf{Param}(t)$에 대한 것이다.

$$
\dfrac{\begin{gathered}\Gamma(f)=t \qquad p:\mathsf{Param}(t) \qquad \Gamma(\vec x)=A_p \qquad \lvert t\rvert\le V\end{gathered}}{\Gamma\vdash^{d}_{V} \mathsf{call}(f,p,\vec x)}
$$

$$
\dfrac{\begin{gathered}\mathsf{Ord}(t) \quad \lvert t\rvert\le V \quad e\le d \quad \Gamma(\vec z)=\Delta \\ \forall p\quad A_p\mathbin{\mathtt{++}}\Delta\vdash^{e}_{V} B_p \qquad (f\!:\!t)::\Gamma\vdash^{d}_{V} c\end{gathered}}{\Gamma\vdash^{d+1}_{V} \mathsf{alloc}_t^e(\vec z,B,f.c)}
$$

배치에서는 $\Gamma_0=\Gamma$, $\Gamma_{i+1}=(f_i\!:\!t_i)::\Gamma_i$, $A_{i,p}=\mathsf{Args}(t_i,p)$로 둔다.
두 번째 전제 줄에서 $i<m$, $p:\mathsf{Param}(t_i)$로 양화한다.

$$
\dfrac{\begin{gathered}g\le d \qquad \forall i<m\quad \bigl(\mathsf{Ord}(t_i)\ \land\ \lvert t_i\rvert\le V\ \land\ e_i\le g\ \land\ \Gamma_i(\vec z_i)=\Delta_i\bigr) \\ \forall i,p\quad A_{i,p}\mathbin{\mathtt{++}}\Delta_i\vdash^{e_i}_{V} B_{i,p} \qquad \Gamma_m\vdash^{g}_{V} c\end{gathered}}{\Gamma\vdash^{d+1}_{V} \mathsf{allocBatch}^g(L,c)}
$$

집합 명령에서는 $M=M^{D}_{Y}$, $\mu_Y(n)=\mathsf{mem}(n,Y)$로 쓴다.

$$
\dfrac{\begin{gathered}r+2\le V \\ \forall Y\in I_S\quad(m\!:\!M^{D}_{Y})::\Gamma\vdash^{d}_{V} c_Y\end{gathered}}{\Gamma\vdash^{d+1}_{V} \mathsf{fresh}_D(Y,m.c_Y)}
$$

$$
\dfrac{\begin{gathered}r+2\le V \quad \Gamma(m)=M \quad \Gamma(v)=D(n) \\ (z\!:\!\mu_Y(n))::\Gamma\vdash^{d}_{V} c\end{gathered}}{\Gamma\vdash^{d+1}_{V} \mathsf{pack}_n(m,v,z.c)}
$$

$$
\dfrac{\begin{gathered}r+2\le V \qquad \Gamma(m)=M \qquad \Gamma(z)=\mu_Y(n) \qquad \Gamma(k)=K(D(n))\end{gathered}}{\Gamma\vdash^{d}_{V} \mathsf{unpack}_n(m,z,k)}
$$

$$
\dfrac{\begin{gathered}\forall y\in I_N\quad(z\!:\!\mu_Y(y))::\Gamma\vdash^{d}_{V} c_y\end{gathered}}{\Gamma\vdash^{d+1}_{V} \mathsf{first}_Y(y,z.c_y)}
$$

$$
\dfrac{\begin{gathered}\Gamma(u)=\mu_Y(x) \\ \forall y\in I_N\ \forall h:R(y,x)\quad(z\!:\!\mu_Y(y))::\Gamma\vdash^{d}_{V} c_{y,h}\end{gathered}}{\Gamma\vdash^{d+1}_{V} \mathsf{next}_{R,x}(u,y,h,z.c_{y,h})}
$$

$Y,y,h,p$가 고르는 본문은 메타수준의 가족이다.
예를 들어 $\mathsf{fresh}$에서 모든 $Y$에 대한 본문을 주되 추가되는 참조 슬롯은 $m$ 하나이다.
실행기의 원천 조건은 $\mathsf{fresh}$에 선언의 근거 $\delta$를 주고 $\mathsf{first},\mathsf{next}$의 사용처와 관계를 제한한다.

Lean 원본 `fd800ec`의 [기본 타입과 호출 규약](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicQuantified.lean#L18), [할당 목록과 여덟 명령](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDescriptor.lean#L30), [원천 조건](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceTree.lean#L29)을 따른다.

<a id="cps-08" name="cps-08"></a>

## 8. 열의 논리적 주소 $\lambda_w$

같은 값을 복사하면 물리적 열 번호가 달라질 수 있다.
그때도 레코드에 적힌 주소 $\ell$을 읽을 수 있게 하는 것이 $\lambda_w$의 역할이다.
$w=(A_w,\lambda_w,q_w,h_w)$에서 $\lambda_w:\mathbb N\to\mathbb N$은 독립적인 자료이므로 같은 행렬에 여러 주소표를 붙일 수 있다.
유효한 레코드 $U=\mathsf{record}_t(i,\ell,\cdots)$이면 정의상 $\lambda_w(i)=\ell$이다.
서로 다른 두 열이 같은 주소를 가질 수 있다.

### 초기화, 절단, 복사, 설치

닫힌 등급 $d$의 명령을 상한 $V$로 시작할 때 $H=V+1$, $F=d$, $q_w=d$, $a_\ast=0$이고, $T,\Gamma,\rho$는 비어 있다.
$\operatorname{seed}(h)$는 각각 $h$개의 $0$과 $h$개의 $1$로 이루어진 두 열의 행렬이다.

$$
A_w=\operatorname{expand}(\operatorname{seed}(V+3),d+1),\qquad \lambda_w(x)=0\quad(x\in\mathbb N).
$$

호출을 준비할 때 활성 열 $j$ 오른쪽을 잘라내는 동안은 같은 주소표를 쓴다.
남은 마지막 열 $j$에서 부모가 존재하는 가장 높은 행을 $m$, 그 행의 부모를 $b$, 복사 구간의 길이를 $L=j-b>0$라 하자.
이 구간을 복사하는 한 번의 전개에서 새 열의 원래 위치와 새 주소는 다음 식으로 정한다.

$$
\theta_{b,L}(x)=\begin{cases}x & x<b,\\ b+((x-b)\bmod L) & x\ge b,\end{cases}\qquad \lambda_{\mathrm{new}}(x)=\lambda_{\mathrm{old}}(\theta_{b,L}(x)).
$$

정의역은 모든 자연수이다. 실제 열로 읽을 수 있는 번호는 새 행렬의 길이가 정한다.
여러 준비 전개가 이어지면 각 전개에서 그 직전의 주소표에 이 식을 적용한다.
예약한 배치 $u$의 열 $i$에 새 주소 $a_\ast$를 설치할 때에는 $A_{w'}=\operatorname{expand}(A_u,0)$, $q_{w'}=q_u$, $\lambda_{w'}=\lambda_u[i\mapsto a_\ast]$이다.
이 설치식은 $\mathsf{alloc},\mathsf{fresh},\mathsf{pack},\mathsf{first},\mathsf{next}$에 한 번씩, $\mathsf{allocBatch}$에는 목록 순서대로 적용된다. $\mathsf{call}$과 $\mathsf{unpack}$에서는 복사로 옛 주소를 살린다.

### 같은 복사에서 행렬의 수와 주소는 어떻게 변하는가

전개 인덱스가 $k$이면 $b$ 앞의 열들을 보존하고 $[b,j)$의 복사본을 $t=0,\cdots,k$ 순서로 잇는다.
원래 열 $y\in[b,j)$의 행 $s$에서 $s<m$이고 동시에 $(y=b\text{ 또는 }b\prec_s y)$일 때만 원래 성분에 $t(M[j,s]-M[b,s])$를 더한다.
여기서 괄호 안은 자연수 뺄셈이다. 다른 성분은 그대로 둔다.
부모가 없는 마지막 열은 제거하고, 빈 행렬은 그대로 두며, 마지막으로 모든 열에서 공통으로 끝에 붙은 영행을 제거한다.
[제4절](#cps-04) 호출에서는 $b=1,j=3,L=2$이다. $\ell_s=\lambda_w(s)$라 쓰면 다음 두 줄을 얻는다.

$$
\begin{aligned}
M_{w'}&=(0,1,2,\mathbf{1},2,1,2),\\
(\lambda_{w'}(x))_{x<7}&=(\ell_0,\ell_1,\ell_2,\underline{\ell_1},\ell_2,\ell_1,\ell_2).
\end{aligned}
$$

따라서 [제3절](#cps-03) 예의 $\lambda_w(1)=17$을 대입하면 새 활성 열의 주소는 $\lambda_{w'}(3)=17$이다.
$\mathsf{unpack}$에서는 복사된 증거의 주소가 보존되고, 집합 이름의 순열 $\pi$는 선언과 타입에 작용한다.

[World](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicGeometry.lean#L16), [initialWorld](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledDispatch.lean#L29), [copyBlock / expand](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/Reference.lean#L230), [origin](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/CopiedOpening.lean#L9), [copyColumns](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/CopiedOpening.lean#L113), [worldAt](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicGeometry.lean#L107), [Site.install](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicAllocation.lean#L39), [Opened](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicUnpackGeometry.lean#L11).

<a id="cps-09" name="cps-09"></a>

## 9. 새 선언을 뒷받침하는 공식

타이핑 규칙은 $D:I_N\to\mathsf{Ty}_r(I)$와 모든 $Y\in I_S$에 대한 분기 $c_Y$를 받는다.
실행기는 $D$가 실제 공식에서 왔다는 증거도 받는다. 이 증거는 명령 트리에 대한 별도의 귀납적 조건에 들어 있다.

### 공식을 타입으로 읽는 재귀

$[A]_\eta=\mathsf{readTy}(A,\eta)$, $N(a)=\mathsf{proc}(a,\bot)$, $C(a,b)=N(\mathsf{proc}(a,N(b)))$라 쓰자.
아래에서 $a=[A]_\eta$, $b=[B]_\eta$이며 $\bar t$는 원래 구조 $I$에서 $\eta$로 평가한 항의 값이다.
$G(x)=[A]_{\eta\langle x\rangle}$에서 $\eta\langle x\rangle$는 새로 바인딩된 변수에 $x$를 준다.

| $Q$ | $[Q]_\eta$ | $Q$ | $[Q]_\eta$ |
| --- | --- | --- | --- |
| $\bot$ | $\bot$ | $\top$ | $\mathsf{proc}(\bot,\bot)$ |
| $t=u$ | $\mathsf{eqv}_s(\bar t,\bar u)$ | $t\in u$ | $\mathsf{mem}(\bar t,\bar u)$ |
| $\neg A$ | $N(a)$ | $A\to B$ | $\mathsf{proc}(a,b)$ |
| $A\land B$ | $C(a,b)$ | $A\lor B$ | $\mathsf{proc}(N(a),N(N(b)))$ |
| $A\leftrightarrow B$ | $C(\mathsf{proc}(a,b),\mathsf{proc}(b,a))$ |  |  |
| $\forall x^s A$ | $\mathsf{all}_s(G)$ | $\exists x^s A$ | $N(\mathsf{all}_s(x\mapsto N(G(x))))$ |

[제7절](#cps-07)의 행 계산을 결과 타입에 적용하면 $\operatorname{rank}(A)=|[A]_\eta|$가 된다. 이 수는 할당과 무관하다.
선언 자료 $\delta=(\Xi,\varphi,\eta)$에서는 $\eta[n]$이 별도로 지정한 자유 수 변수에 $n$을 주므로 $\mathsf{family}(\delta)=(\operatorname{rank}(\varphi),n\mapsto[\varphi]_{\eta[n]})$이다.
예컨대 $\varphi(n;Y)=\forall X\,(n\in X\to n\in Y)$이면 다음과 같다.

$$
D(k)=\mathsf{all}_S\bigl(X\mapsto\mathsf{proc}(\mathsf{mem}(k,X),\mathsf{mem}(k,\eta(Y)))\bigr).
$$

두 멤버십 타입의 행은 $0$, 그 사이 절차의 행은 $2$, $D(k)$의 행은 $4$, 이 선언의 marker 행은 $6$이다.
폭 계산에는 자유 매개변수 $Y$의 값이 들어간다. 양화된 $X$는 각 호출의 인덱스이다.

### 원천 조건이 정확히 요구하는 것

$S(c)$를 $\mathsf{SourcedWith}(\mathrm{Permits}(P,R),c)$라 쓰자. $P$는 외부 이름이고 $R$은 허가된 비교 관계이다.

$$
S(\mathsf{fresh}_D(Y,m.c_Y))\ \Longleftrightarrow\ (\exists\delta\in\mathsf{Recipe}(I)\;\mathsf{family}(\delta)=(r,D))\ \land\ \forall Y\in I_S\;S(c_Y).
$$

$\mathsf{call},\mathsf{unpack}$에서는 $S$가 참이다. $\mathsf{alloc},\mathsf{allocBatch}$는 저장할 모든 본문과 후속 명령에, $\mathsf{pack}$은 후속 명령에 $S$를 요구한다.
$\mathsf{first}_Y$는 $Y=P$, $\mathsf{next}_{R',x}$는 그 슬롯의 이름 $Y=P$와 $R'=R$을 요구하며, 둘 다 모든 허용된 응답의 분기에 $S$를 요구한다.
실행기는 위 존재 명제에서 하나의 $\delta$를 고른다. 같은 가족을 주는 서로 다른 공식이나 할당이 있을 수 있다.
저장된 레코드의 원천 조건은 모든 호출 본문에 $S$가 성립하고 모든 자식 레코드도 같은 조건을 만족한다는 것이다. $\mathtt{Linked}$는 이를 현재 환경의 모든 슬롯에 요구한다.

[rank / readTy](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicQuantified.lean#L75), [Recipe / family](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDeclarationHistory.lean#L19), [Permits](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceTree.lean#L31), [SourcedWith](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceTree.lean#L42), [execute](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicLinkedExecution.lean#L55).

<a id="cps-10" name="cps-10"></a>

## 10. 새 이름이 들어갈 자리의 하한과 예약

$\mathsf{fresh}_D$를 읽는 상태에서 $\delta=(\Xi,\varphi,\eta)$를 택했다고 하자.
설치 열 $i$는 두 조건을 만족해야 한다. 하나는 $T(i)$가 비어 있다는 것이고, 다른 하나는 $\eta$의 내부 이름들이 모두 $i$보다 앞선다는 것이다.

### 이력의 한계와 자유 집합 매개변수

$\ell(\tau)$를 이력에서 계산하는 수라 하자. 복사 직전의 마지막 열과 복사 구간의 길이를 각각 $j,L$로 쓰면 다음이 정의이다.

$$
\begin{aligned}
\ell(\mathtt{empty})&=0,&\ell(\mathtt{retain}(\tau))&=\ell(\tau),\\
\ell(\mathtt{fresh}(\tau,i,\delta,\cdots))&=\max(\ell(\tau),i+1),&\ell(\mathtt{copy}(\tau,j,L,\cdots))&=j+L.
\end{aligned}
$$

$i\ge\ell(\tau)$이면 $T(i)=\mathsf{none}$이다. 복사할 때에는 기존 표의 $j$ 미만 부분과 복사본 한 블록만 새 표에 남긴다.
$E(\eta)$는 $\Xi$에서 집합 sort인 모든 슬롯의 값을 순서대로 읽은 유한 목록이다. $B$를 추가 예약 이름들의 목록이라 하자.
$Y_j=\nu(j+1)$로 쓰고 다음 조건의 증거로 자연수 $h$ 하나를 택한다.

$$
\forall X\in E(\eta)\mathbin{\mathtt{++}} B\ \forall j\in\mathbb N\ (X=Y_j\ \Longrightarrow\ j<h),\qquad \mathsf{sourceWidth}(\tau,\eta,B)=\max(\ell(\tau),h)+1.
$$

단사성 때문에 목록의 한 값에는 내부 열 번호가 많아야 하나이고 목록은 유한하므로 $h$가 존재한다. Lean은 존재 증명에 고전적 선택을 적용한다.
$\mathsf{fresh}$는 $B=[]$와 하한 $a=\mathsf{sourceWidth}(\tau,\eta,[])$를 사용한다. $i\ge a$이면 빈자리 조건과 모든 $Y_j\in E(\eta)$에 대한 $j<i$가 함께 따른다.

### 실행기의 예약 자료

행 $H>V$에서 끝점 $q$와 길이 $F$인 연료 사슬이란 $c_0,\cdots,c_{F-1}$로서 $s<t$이면 $c_s\prec_H^w c_t$이고 모든 $s<F$에 대해 $c_s\prec_H^w q$인 것이다.
현재 등급이 $d+1\le F$이므로 마지막 원소 $b=c_{F-1}$가 존재한다. $q=q_w$와 $o=\max(\ell(\tau),a)$를 둔다. 여기서는 $o=a$이다.
$\mathtt{prepareOne}$은 $\mathtt{fork}$에 한 칸을 요청한다. $\mathtt{fork}$는 $b\prec_H^w q$에 대해 다음 조건을 만족하는 배치 $u$와 표지열 $p_0,\cdots,p_{o+1}$를 택한다.

$$
A_u\mathrel{\triangleleft_{\mathrm{BM4}}^{+}} A_w,\quad q\le p_s,\quad p_{o+1}=q_u,\quad q_u+3\le\#M_u,\quad s<t\ \Longrightarrow\ (\forall k<H\;p_s\prec_k^u p_t).
$$

$x<q$인 열은 옛 주소와 모든 행의 부모를 보존한다. 각 $p_s$는 $k<H$에서 $q$의 모든 기존 $k$-선조를, 임의의 $k$에서 $b$의 모든 기존 $k$-선조를 자기 $k$-선조로 갖는다.
설치 열은 $i=p_o$이다. $H>0$이므로 표지들이 엄격히 증가하여 $p_o\ge o\ge a$이다. $r+2\le V<H$이므로 $i\prec^u_{r+2}q_u$도 따른다.
따라서 $\mathtt{SourceAt}_{\nu,T}(i,r,D)$의 네 자료는 $\delta$, 가족 일치 $\mathsf{family}(\delta)=(r,D)$, 빈자리 $T(i)=\mathsf{none}$, 그리고 $E(\eta)$ 안의 모든 $Y_j$에 대한 $j<i$의 증거이다.

[Prefix.limit / vacant](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDeclarationHistory.lean#L169), [parameters](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicMarkerParameters.lean#L36), [earlierBound / sourceWidth](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredAllocation.lean#L129), [Chain](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFuelAllocation.lean#L19), [prepareOne](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledDispatch.lean#L60), [fork](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFuelAllocation.lean#L83), [Reserves](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicCallReserve.lean#L13).

<a id="cps-11" name="cps-11"></a>

## 11. 예약을 만드는 전개와 실제 설치

### 예약 자료의 존재 증명에서 사용하는 배치

[제4절](#cps-04) 호출처럼 $q$ 오른쪽을 자르고 마지막 열의 최고 부모를 찾는다.
최고 행과 부모가 $(H,b)$에 이를 때까지 현재 부모에서 전개 인덱스 $2$로 준비한다. 각 준비에서 $q$는 같고 주소표는 [제8절](#cps-08)의 복사식을 따른다.
양의 행렬 하강에 대한 정초 귀납법으로 이 노출 과정이 유한함을 보인다. 마지막으로 잘라낸 행렬을 $\widetilde A$, 그 단계의 주소표를 $\widetilde\lambda$, $L=q-b$로 쓰자.
$\mathtt{atPivot}$는 등급 $1$과 $o+1$개의 여유 위치를 주어 호출을 준비하므로 실제 전개 인덱스는 $1+(o+1)+2=o+4$이다.
번호 $s$인 표지는 $[b,q)$의 $(s+1)$번째 복사본의 첫 열이다(원본의 복사 번호는 $0$).

$$
\begin{aligned}
A_u&=\operatorname{expand}(\widetilde A,o+4), &\lambda_u&=\widetilde\lambda\circ\theta_{b,L},\\
p_s&=b+(s+1)L=q+sL\quad(0\le s\le o+1), & (i,q_u)&=(p_o,p_{o+1}).
\end{aligned}
$$

복사본들의 첫 열은 모든 행 $k<H$에서 차례로 선조가 된다. 이 성질이 marker를 $q_u$에서 읽게 한다.

### 선택 함수가 보장하는 범위

Lean에서 $\mathtt{fromRoute}$의 결론은 $\mathtt{Nonempty}(\mathtt{Reserves})$이고 $\mathtt{fromEdge}$는 여기에 $\mathtt{Classical.choice}$를 적용한다.
위 복사식은 그 존재 증명에서 직접 만들어 주는 증거 하나를 기술한다. 실제 선택값에 대해 쓸 수 있는 조건은 [제10절](#cps-10)의 $\mathtt{Reserves}$ 필드들이다.
예를 들어 $u$에서 옛 $q$보다 크고 새 행렬의 길이도 넘는 지점의 주소 하나를 바꾸어도 그 필드들은 모두 성립한다. 따라서 그 조건만으로 모든 자연수에서의 $\lambda_u$가 유일하게 정해지지는 않는다.
$\mathsf{unpack}$에서도 $\mathtt{Opened}$가 복사 열의 주소와 위치를 명시한다. [제6절](#cps-06)의 인덱스 $3$ 전개는 그 증거를 만드는 구체적 구성이다.

### 선택된 자료에서 결정되는 후속 상태

$\delta,u,(p_s)_s$를 고정하고 $i=p_o$, $Y_i=\nu(i+1)$라 두자. 다음 식은 어떤 허용된 선택에도 성립한다.

$$
\begin{aligned}
A_{w'}&=\operatorname{expand}(A_u,0), &q_{w'}&=q_u, &\lambda_{w'}&=\lambda_u[i\mapsto a_\ast],\\
T'&=T[i\mapsto\delta], &Y_i&=\nu(i+1), &M&=\mathsf{key}^{i,a_\ast}_{r,D}(Y_i),\\
\Gamma'&=(m:M^{D}_{Y_i})::\Gamma, &\rho'&=\rho[m\mapsto M], &(d',c')&=(d,c_{Y_i}),\\
\tau'&=\mathtt{fresh}(\tau,i,\delta,\cdots), &F'&=F-1, &a'_\ast&=a_\ast+1.
\end{aligned}
$$

생략한 두 증명은 $T(i)=\mathsf{none}$과 $\eta$에 대한 $j<i$ 조건이다. 옛 슬롯의 값은 보존하고 참조 증명은 $T',w'$에 맞춘다.
$d+1\le F$에서 $h'_F:d\le F-1$을 얻는다. 연료 사슬은 마지막 원소를 빼서 길이 $F-1$로 새 끝점에 보존한다.

[exposure](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicExpose.lean#L56), [atPivot](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicCallReserve.lean#L26), [fromEdge](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicCallReserve.lean#L64), [laterActive](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicGeometry.lean#L256), [padded](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicGeometry.lean#L320), [fresh / extend](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredAllocation.lean#L116), [dispatch](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredExecution.lean#L47), [Opened](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicUnpackGeometry.lean#L11).

<a id="cps-12" name="cps-12"></a>

## 12. 예제 하나를 끝까지 계산하기

표준 구조에서 $V=2$, $H=3$, $P=\nu(0)$로 두고 허가 관계로 공관계 $R=\varnothing$를 택한다.
$D(n)=\mathsf{eqv}_N(n,n)$이므로 $r=0$이고 marker 행은 $2$이다. 다음은 빈 문맥의 등급 $3$ 명령이다.

$$
\mathsf{fresh}_D\bigl(Y,m.\mathsf{first}_P(y,z.\mathsf{next}_{R,y}(z,y',h,z'.E_{y',h}))\bigr).
$$

$h:R(y',y)$가 불가능하므로 등급 $0$의 분기 가족 $E_{y',h}$는 공집합에서의 함수로 주어진다.
$\mathsf{next}$는 $z:\mathsf{mem}(y,P)$에서 등급 $1$로, $\mathsf{first}$는 그 바깥에서 등급 $2$로 도입된다. 따라서 예제의 첫 단계에는 실제로 실행할 후속 본문이 있다.
아래에서는 허용된 증거로 $\delta=([],n=n,\varnothing)$와 $h_0=0$을 택하고 [제11절](#cps-11)의 복사 구성을 사용한다.
다른 고전적 선택값에서도 성립해야 하는 결론은 [제11절](#cps-11)의 명세에 적었다.

### 1. 시작 행렬과 설치 열

$v_t=(t,t,t,t)$로 쓰자. $d=3$에서 초기 행렬은 $\operatorname{expand}(\operatorname{seed}(5),4)=(v_0,v_1,v_2,v_3,v_4)$이다.
$q=F=3$, 초기 연료 사슬은 $(0,1,2)$, 모든 주소는 $0$이다. 빈 이력과 자유 집합 매개변수가 없는 할당에 $h_0=0$을 쓰면 $a=o=1$이다.
$v_4$를 제거하면 활성 열 $3$의 최고 부모가 행 $H=3$의 $b=2$이므로 바로 노출되어 있다. $L=3-2=1$이다.

### 2. 예약과 한 번의 설치

전개 인덱스는 $o+4=5$이다. 복사되는 원래 열은 $v_2$ 하나이고 각 복사본에서 아래 식의 처음 세 좌표만 증가한다.

$$
\begin{aligned}
B_t&=(2+t,2+t,2+t,2),& A_u&=(v_0,v_1,B_0,B_1,B_2,B_3,B_4,B_5),\\
(p_0,p_1,p_2)&=(3,4,5),& (i,q_u)&=(4,5),\\
A_{w'}&=(v_0,v_1,B_0,B_1,B_2,B_3,B_4),& q_{w'}&=5.
\end{aligned}
$$

예약 시의 복사는 영 주소표를 보존한다. 첫 설치에 줄 주소도 $a_\ast=0$이므로 $\lambda_{w'}(4)=0$이고 다음에 줄 주소는 $1$이다.
행 $2$에서 열 $5$의 부모가 열 $4$이므로 marker 슬롯의 참조 증거 $4\prec^{w'}_2 5$를 직접 확인할 수 있다.

### 3. 다음에 읽는 명령

이제 $T'(4)=\mathsf{some}(\delta)$, $Y_4=\nu(5)$, $\Gamma'=[m:M^{D}_{Y_4}]$, $\bar\rho'(m)=\mathsf{key}^{4,0}_{0,D}(Y_4)$, $F'=2$이다.
$\mathsf{fresh}$의 유일한 응답 $\star$를 사용하면 $\mathsf{first}_P(y,z.\mathsf{next}_{R,y}(z,y',h,z'.E_{y',h}))$에 도달한다.
이 다음 명령에서 비로소 외부의 $y$를 받는다. 위 계산에서 한 $\mathsf{fresh}$에 대응한 행렬 전개 인덱스는 차례로 $0,5,0$이다.
표준 이름 공급원 $\nu(k)=\{k\}$를 쓰면 여기서 $Y_4=\{5\}$이다. 공식 $n=n$은 모든 수에서 참이다. 이 계산에서 멤버십 토큰을 만드는 근거는 $\mathsf{pack}$에 전달하는 $m:M^{D}_{Y_4}$와 $v:D(n)$이다.

[initialWorld / initialChain](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledDispatch.lean#L29), [start](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledExecution.lean#L77), [atPivot](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicCallReserve.lean#L26), [fork](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFuelAllocation.lean#L83), [fresh](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredExecution.lean#L47), [fullSupply](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDescriptorHeap.lean#L25), [expandRaw / expand](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/Reference.lean#L249).

<a id="cps-13" name="cps-13"></a>

## 13. 한 단계 하강에서 $Z_2$의 상한까지

### 1. 최소원리의 증명에서 닫힌 명령을 얻는다

$\varphi(y,x)$가 자연수 위의 산술적 비교식이고 $R(y,x)$를 그 표준 해석이라 하자. 출발점은 다음 문장의 $Z_2$ Hilbert 유도 $D$이다.

$$
\operatorname{Min}(\varphi)=\forall X\bigl((\exists x\;x\in X)\to\exists x\,(x\in X\land\forall y\,(\varphi(y,x)\to y\notin X))\bigr).
$$

$\mathtt{prepareRestricted}$가 결론을 보존하면서 집합 등식과 외연성의 사용을 정리한 유도를 준다. 컴파일러는 이 유도에서 생산자 $P_D$를 얻는다.
소비자는 지정된 이름 $P=\nu(0)$에서 비공집합의 원소를 $\mathsf{first}$로 요청하고, 제안된 최소 원소 $x$의 수신증이 있으면 $\mathsf{next}$로 더 작은 원소를 요청한다.
생산자와 소비자를 연결하면 $\Gamma=[]$인 닫힌 명령을 얻는다. $V=\mathtt{proofCap}(\varphi,D)$는 응답 전에 정해지며 이 명령의 등급은 $V+1$이다.

### 2. 수신증의 출처를 실제 실행 이력에 연결한다

각 단계는 유효한 참조, 저장 등급을 지탱하는 연료 사슬, 원천 조건을 보존한다. 레코드의 저장 등급이 $g$이면 타입 행은 $H$ 미만이고 그 열까지 길이 $g$의 $H$-사슬이 있으며 모든 자식에도 같은 조건을 재귀적으로 요구한다.
환경이 수신증을 잊은 뒤에도 전체 응답 이력을 보존한다. 빈 환경에서 출발한 실행이 $\mathsf{next}$를 $x$에 발행하면, $x$는 앞서 실제로 받은 응답이다.

### 3. 원래 순서의 하강열을 한 항 연장하면 기계가 한 번 진행한다

실제 실행의 응답들이 모두 유한 $R$-하강열 $s$에 속한다고 하자. 가장 최근 원소를 왼쪽에 써서 한 원소 연장을 $y::s$라고 한다.
내부 명령에는 $\star$, $\mathsf{first}$에는 $y$로 답한다. $\mathsf{next}$가 $x$의 선행자를 요구하면 $x$는 $s$에 있으므로 확장열에서 그 출현 바로 왼쪽의 $z$를 택한다. 그러면 $R(z,x)$이다.
어느 경우든 호환되는 실행이 한 단계 연장되며 후속 행렬은 엄격히 작다. 내부 명령도 원래 하강열의 한 항 연장에 대응할 수 있다.

### 4. 도달 행렬의 최소값을 취해 순서 매장을 얻는다

$\mathcal A_x$를 $x$에서 끝나는 어떤 유한 $R$-하강열과 호환되는 실제 실행의 끝 행렬들의 집합으로 둔다. 한 항 열 $[x]$에 3단계를 적용하면 초기 행렬보다 작은 원소가 하나 있다.
BM4 정렬순서에서 $f(x)=\min\mathcal A_x$로 두자. 이를 달성하는 실행에서 $R(y,x)$로 한 번 연장하여 얻은 행렬을 $B$라 쓰면 다음 부등식이 성립한다.

$$
f(y)\ \le_{\mathrm{BM4}}\ B\ \mathrel{\triangleleft_{\mathrm{BM4}}^{+}}\ f(x)\ \mathrel{\triangleleft_{\mathrm{BM4}}^{+}}\ \operatorname{seed}(V+3).
$$

$R$의 전비교성으로 $f$는 순서 매장이 된다. $Z_2$가 최소원리를 증명하는 재귀적 선형순서 표시들에 대해 상한을 취하면 $|Z_2|_{\mathrm{WO}}\le\operatorname{ot}(\mathrm{BM4})$를 얻는다.
이 비교는 메타이론에서 BM4의 정렬성, 표준 모형 및 고전적 선택을 사용한다. 반대 부등식은 각 유한 높이의 seed 아래를 덮는 별도 증명을 사용한다.

[prepareRestricted](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/PeirceSetEquality.lean#L58), [minimum](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicZ2Compiler.lean#L48), [link](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenChallenger.lean#L209), [nextAuthorized](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicReceiptHistory.lean#L263), [advanceRun](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceRanking.lean#L66), [rankFromEntry](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceRanking.lean#L80), [embedPresented](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicZ2Ranking.lean#L48), [ordinal comparison](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Comparison.lean#L63), [matrixWellOrder](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/MatrixWellOrder.lean#L12), [equality](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean#L46).
