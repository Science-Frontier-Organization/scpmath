# 重读支持的预算层次

证据 C 与 H。分级限于下述证明及明确对应的 Lean 类型。本文不作优先权判断。类定义和量词见 [DEFINITIONS](DEFINITIONS.md)，常数 $B=1024M$ 及全长覆盖界见 [TRANSFER](TRANSFER.md)。这部分大多数陈述对具体困难语言没有要求。只有最后把严格区间落到一个已知数值时才使用移位构造。

## 1　固定额外数目的重读可以统一消去

**命题。** 任意非负整数值预算 k 和任意固定整数 $c\ge0$ 都满足
$$
 \mathcal R(k+c)=\mathcal R(k).
$$
更一般地，若 $k(n)\le u(n)$ 对所有充分大的 n 成立，则 $\mathcal R(k)\subseteq\mathcal R(u)$。

**一次缓存的构造。** 先在不读输入的情况下选择 $i\in\{0,\ldots,n\}$。若 $i=n$，直接执行旧程序。若 $i<n$，实际读一次该位，将 i 和真值留在工作区。模拟原程序，遇到同一地址的读请求时直接使用这份真值。其他地址的请求和非确定性选择照旧。所有旧输入都使用同一台新机器。对每个选定的 i，旧接受查询串 t 恰好给出新的串
$$
 S_i(t)=
 \begin{cases}
 [i]\mathbin{+\!\!+} (t\text{ 中删去全部 }i),&i<n,\\
 t,&i=n.
 \end{cases}
$$
反向也成立，因为预读的是真位，不能选择答案。取任一旧的合规串。若成本已不超过 k，选择跳过。否则选择一个重复位，得到成本降低一的新串。存在见证允许在证明中按旧串选择 i，机器的执行过程仍然先猜 i 后模拟。所有错误选择也不能产生假阳性。成本为额外一个地址、一个真值和有限控制。对固定 c 迭代，仍为对数空间。反向包含来自预算单调性。

若 k 与 u 在 $n\ge N$ 上有序，较短长度上任何计算的重读支持都至多为 $n<N$，故任意 $\mathcal R(k)$ 语言也在 $\mathcal R(u+N)$。用上式即可。特别地，固定常数预算甚至所有 O(1) 预算的并集均等于只读一次类。此处不能取 $c=c(n)\to\infty$，也没有给出同一结论的确定性版本。

机械对应为 [CacheExact.memoize](lean/CacheExact.lean)、[Allowance.add_constant](lean/Allowance.lean) 和 eventually_mono。控制字同时编码原状态 q 和缓存内容。对活动 q 使用 $3+2((n+1)q+i)+b$，原 1、2 终点保留。新 0 作为首次选择位置。越界猜测在旧模拟中直接拒绝。这里的统一实现与 [TRANSFER](TRANSFER.md) 中分开枚举每份记录的非一致计数有不同用途。

## 2　虚拟长度变换

对可由输入无关的固定长度项计算、且多项式有界的 K，令
$$
 W_m(x)_i=\begin{cases}x_i&i<|x|,\\0&i\ge |x|,\end{cases}\quad 0\le i<m,\qquad
 T_K F(x)=F(W_{K(|x|)}(x)).
$$
则
$$
 F\in\mathcal R(k)\ \Rightarrow\ T_K F\in\mathcal R(k\circ K),\qquad
 F\in\mathrm L\ \Rightarrow\ T_K F\in\mathrm L.
$$
同样的纸证适用于用对数空间根据长度算出 K 的情形。使用给定的虚拟长度模拟旧机。若旧地址 $j\ge K(n)$，即使 $j<n$ 也不许请求物理输入。若 $n\le j<K(n)$，回答零。其余原样请求。虚拟计算中每次请求 $j<K(n)$ 被准确地保留或删除。反向每个真实接受计算也来自一个旧机接受计算。若扩大新机的控制字和分支字范围，必须拒绝不对应旧状态或旧选择的取值。确定性原机不引入新选择。于是删除的是所有 $j\ge n$ 的旧请求，保留的地址互异性不受破坏。若原串总成本为 r，新串成本至多 $r$ 且至多 $\min(K(n),n)$。

见 [Window.retape_cost](lean/Window.lean)、[Virtual.mapped_ok](lean/Virtual.lean)、[Rescale.rescale](lean/Rescale.lean)、scale_L、scale_limit。单探针正规形在此重要。当 $K(n)>n$ 时，简单把公式内的长度常量替换掉会让按物理长度截断的循环少跑若干次。我们先把循环变成逐步控制流，随后模拟每一步。

## 3　有理比例上出现任何平台都意味着饱和

固定整数 $0\le a<b\le d$，写 $C_j=\mathcal R_{j/d}$。以下结论不依赖已知下界。

1. $C_a=C_b$ 当且仅当 $C_a=\mathrm{NL}$。
2. $\mathrm L\cap C_a=\mathrm L\cap C_b$ 当且仅当 $\mathrm L\subseteq C_a$。
3. 对任意 $F\in\mathrm{NL}\setminus C_a$，存在整数 $h\in[a,d-1]$，使得
$$
 T_{K_h}F\in C_b\setminus C_a,\qquad K_h(m)=\left\lfloor\frac{(a+1)m}{h+1}\right\rfloor .
$$
若 F 有确定性对数空间算法，所给分离语言也有。这里没有要求确定性算法本身满足较高档的存在预算。

**证明。** $C_d=\mathrm{NL}$，因为重读的不同输入位不可能超过 n。由有限序列的单调性，存在 h 使 $F\notin C_h$ 但 $F\in C_{h+1}$。由于 $K_h(m)(h+1)\le(a+1)m$，按第二节模拟，有 $T_{K_h}F\in C_{a+1}\subseteq C_b$。

若还有 $T_{K_h}F\in C_a$，取
$$
 U_h(n)=\left\lceil\frac{(h+1)n}{a+1}\right\rceil
       =\left\lfloor\frac{(h+1)n+a}{a+1}\right\rfloor .
$$
由 $a\le h$，
$$
 n(h+1)\le U_h(n)(a+1)\le n(h+1)+a <(n+1)(h+1).
$$
故 $K_h(U_h(n))=n$ 且 $U_h(n)\ge n$。先把 n 位补到 $U_h(n)$，再取回前 n 位，逐位恢复 F。模拟的成本至多 $\lfloor a U_h(n)/d\rfloor$。当 $h=a$，$U_h(n)=n$。当 $h>a$ 而 $n\ge a^2$ 时，
$$
 a U_h(n)(a+1) \le an(h+1)+a^2
       \le hn(a+1)
$$
因为 $(h-a)n\ge a^2$。由第一节的最终单调性得到 $F\in C_h$，矛盾。第三项得证。对第一、二项，若右侧不成立，就在相应的范围选 F 应用第三项，否定左侧。反向由嵌套关系立即得到。证毕。

[Plateau.list_witness、plateau、L_plateau](lean/Plateau.lean) 分别核验这三项。分母不同时可取公共分母。还给出一个互相独立的取整检查。[Hierarchy.strict_witness](lean/Hierarchy.lean) 将见证短于 $a^2$ 的输入统一改成空串答案，同时这些长度上 $U_h$ 改成零，再逐档下降。这条证明完全不调用统一缓存，有限异常直接由全长下界吸收。

## 4　严格层次和见证的显式程度

移位语言 $H\in\mathrm L\setminus\mathcal R_{1/B}$。因此对
$$
 0\le\alpha<\beta\le1,\qquad \alpha\le 1/B
$$
有
$$
 \mathcal R_\alpha\subsetneq\mathcal R_\beta,\qquad
 (\mathcal R_\beta\setminus\mathcal R_\alpha)\cap\mathrm L\ne\varnothing .
$$
有理端点的整数式由 [Hierarchy.hierarchy](lean/Hierarchy.lean) 和 [Plateau.examples](lean/Plateau.lean) 证明。即使 $\beta$ 很小，$\mathcal R_\beta$ 也严格包含只读一次类。对实数端点，在区间内部选有理 $\alpha',\beta'$ 满足 $\alpha\le\alpha'<\beta'\le\beta,\ \alpha'\le 1/B$，若 $\alpha=1/B$ 直接取 $\alpha'=\alpha$。再用单调性即可。这一步是纸证，不给机器任何读取实数的能力。

指定有理数对时，分离语言来自包含至多 $d-a$ 个明确算术填充的列表。要确定哪一个，证明使用 H 在这些预算下的成员关系，并未给出从端点有效选择 h 的算法。对于 $\alpha=0$ 有更直接的显式选取。任取整数 $c$ 使 $1/c\le\beta$，在长度 m 上取前 $\lfloor m/c\rfloor$ 位计算 H。上界来自总地址数，若有只读一次算法，在长度 n 补到 $cn$ 后即可只读一次地计算 H。对任意 $k(m)=o(m)$ 同理，因 $k(cn)\le\lfloor n/B\rfloor$ 最终成立。此显式语言同时排除所有次线性预算。

若任意两个实数比例 $\alpha<\beta$ 的类相同，取其间两个有理数，夹逼后用第三节得到两者均是 NL。L 中的对应结论也成立。该判据未定位饱和阈值。特别地，未证明每个 $\delta<1$ 都能与 NL 分开。
