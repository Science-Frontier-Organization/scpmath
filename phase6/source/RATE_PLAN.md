# 无需实数的八段参数换算

辅助记录 · Companion　[C · 布尔语义只读一次的覆盖下界](../units/C.md) · [版本与勘误 · Edition notes](../EDITION.md)

2026-12-22。实施方案。另取 $p=2^{42}$，$b\ge100$，$L=8pb$，$n=(2p-1)L$，$q=n/4,\ g=2L,\ h=e=n/2-g,\ f=g,\ k=j=(p-1)L$。取 $r\le 2^g$，$s=2^{n-b}$，$t=n/65536$，$M=2^{n-b-12t}$。n 是固定大整数倍，任意充分大的位串可先固定不足一块的尾位。
1. $V(n,k)a^k c^n\le(a+c)^n c^k$，$0<a\le c$，由 Pascal。$u^i(u+i)\le (u+1)^i u$ 及 $(u+1)^i(u+1)\le u^i(u+1)+i(u+1)^i$ 均归纳。$x\ge y>0$ 时比率 $(x/y)^k$ 单调。
2. 对 $n=2k+j,\ k\le(p-1)j,\ 4p s_0\le j$，取 $a=2p-1,c=2p+1$，得 $V(n,k)2^{s_0}\le2^n$。关键为 $((2p)^2)^{p-1}(2p)(4p+1)\le(ac)^{p-1}c(4p)$，用上一项反向 Bernoulli 与小数值恒等式。大 p 取 $s_0=2b$，私有条件留 $L+2$ 的差。边际阈值取 $p=7,\ k=\lfloor11l/24\rfloor,\ s_0=n/2048,\ n/3\le l\le n$。
3. 稀球 $V(n,g)\le2^{44g}$ 由 $a=1,c=p$ 与 $(1+1/p)^n\le4^g$ 得，分组长度 $p/2$。故 $B\le2^{92g}$。$U\le2^{n/2+g}$，$(513/512)^t\ge2^{t/512}$，而 $t/512 > 94g+b$。又 $n/2048>12t+92g+b+4$。合并即满足 Arithmetic。$8s+4096^tM\le2^{n-b+4}$。本方案独立于 ONCE_REVIEW 中纸笔代入的常数。
