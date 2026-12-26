# 白板手把手精读导引：跨分支块级耦合 PEP（B-PEP）与 $13/10$ 突破

> **目的**：用同济大二已经修完的《数学分析》《高等代数》《概率论》语言，把整篇论文的核心逻辑拆成 **5 张白板**，让你不看稿子就能在 15 分钟内从零推完，并稳稳接住教授或审稿人最刁钻的 6 个追问。

---

## 白板 1：我们要解决什么问题？（30 秒说清背景）

- 目标：在任意维度 $\mathbb{R}^d$ 上最小化 $L$-光滑凸函数 $f(x)$，**只允许用最原始的纯梯度下降** $x_{t+1} = x_t - (h_t/L)\nabla f(x_t)$（不加动量、不看函数值 $f(x_t)$、不知道初始距离 $R = \|x_0 - x^\star\|$）。
- 60 年演化脉络：
  1. 经典固定步长 $h_t = 1$：$O(1/T)$。
  2. **Silver Stepsize**（Altschuler–Parrilo 2023/2025）：靠递归长短交替步长提速到 $O(T^{-s})$，$s = \log_2(1+\sqrt{2}) \approx 1.271553$；且 2026 年 9–11 月已被证明是**所有确定性预置步长**的绝对极限。
  3. **Divilkovskiy（2026-12-23, `arXiv:2612.38130`）**：首次证明允许自适应或随机预置步长可以打破 Silver，推到 $51/40 = 1.275$（超越 Silver $+0.00345$）。
  4. **我们的结果**：把超越幅度放大 **$8.25\times$** 到 **$13/10 = 1.300$**，同时给出：
     - **4 块 Comb 树（$129/100 = 1.290$）**：只需要 **4 个正有理权平方项**；
     - **5 块 Swap-Sym 树（$32/25 = 1.280$）**：**总步数 $T$ 100% 确定，零拒绝采样**；
     - 强凸重启复杂度从 $\kappa^{0.7864}$ / $\kappa^{0.7843}$ 刷新到 **$\kappa^{10/13} = \kappa^{0.7692}$**。

---

## 白板 2：两个大一/大二级别的代数底座（无任何高深工具）

归一化 $L = 1$（把 $f$ 除以 $L$，$x$ 不动），记 $g_i = \nabla f(x_i)$，$G_i = \|g_i\|^2$，$y_i = x_i - g_i$，$p_i = f(x_i) - \frac{1}{2} G_i$。

1. **光滑凸插值不等式（大一数分泰勒展开 + 凸性）**：对任意两点 $x_i, x_j \in \mathbb{R}^d$（包括最优解 $x^\star$），
   $$I_{\mathrm{sup}}(i, j) := p_j - p_i - \langle g_i, y_j - y_i \rangle \ge 0.$$
   *白板一行证明*：对 1-光滑凸函数 $\tilde f(x) = f(x) - \langle g_i, x \rangle$（最小值在 $x_i$），在 $x_j$ 走一步单位梯度下降得 $\tilde f(x_i) \le \tilde f(x_j - \nabla\tilde f(x_j)) \le \tilde f(x_j) - \frac{1}{2}\|\nabla\tilde f(x_j)\|^2$，展开即为 $I_{\mathrm{sup}}(i,j) \ge 0$。

2. **块的「质量 $M$」与「信用额 $C$」**：
   一段 $e$ 步的步长序列 $\sigma = (h_0, \dots, h_{e-1}) \ge 0$ 有观测数 $N = e + 1$、质量 $M = 1 + \sum_{i=0}^{e-1} h_i \ge 1$，以及信用额
   $$C(\sigma; x_{\mathrm{in}}) := \sum_{i=0}^{e-1} h_i\bigl[2(f_i - f_e) + (1 - h_i)G_i\bigr] - M(M - 1)G_e.$$
   - **块不等式（Lemma 2.1）**：对**任意**满足插值的支撑点 $(v, w)$（哪怕它来自另一条反事实分支！），
     $$I_{\mathrm{block}} := \|x_{\mathrm{in}} - v\|^2 - \|y_e - v\|^2 - 2M(p_e - w) - M^2 G_e - C = 2\sum_{i=0}^e \beta_i\bigl[w - p_i - \langle g_i, v - y_i\rangle\bigr] \ge 0.$$
   - 把 $(v, w) = (x^\star, f^\star)$ 代入即得目标误差主界：$C + 2M(f(x_e) - f^\star) \le \|x_{\mathrm{in}} - x^\star\|^2$。因此**只要证明 $\mathbb{E}[C] \ge 0$，就自动得到 $\mathbb{E}[f(x_e) - f^\star] \le \frac{\|x_0 - x^\star\|^2}{2M}$！**
   - **有限 $M$ 精确拼接恒等式（Lemma 2.2，最关键的代数奇迹）**：把质量 $A$ 和 $B$ 的两块用连接步长 $h = 1 + q$ 拼起来（总质量 $M_{\mathrm{tot}} = A + q + B$），展开后**所有关于质量的一次项全部精确抵消，零 $O(1/M)$ 误差**：
     $$C_{\mathrm{joined}} - C_A - C_B = 2(A+q)(p_A - p_B) + (A^2 - q^2)G_A - (M_{\mathrm{tot}}^2 - B^2)G_B.$$

---

## 白板 3：核心创新——反事实鬼影分支耦合（Ghost-Branch Coupling）

**为什么旧方法卡死在 $1.27513$？**  
旧方法只在“实际走过的那一条路径”上用标量不等式 $R_{ij} \ge 0$ 凑数，浪费了不同随机分支之间共享同一个目标函数 $f$ 的强几何约束。

**我们的突破想法**：
1. 取一棵固定比例的递归树（比如 4-Block Comb：共享前缀块 $B_0$ 质量 $0.3537M$，随后以概率 $w_1$ 走单叶块 $B_1$，或以概率 $w_3$ 走两块 $B_2 \to B_3$，每条根到叶路径总质量严格等于 $M$）。
2. **实际运行算法时**：只掷一次硬币选一条路径，只在选中的路径上递归采样并查询梯度。
3. **但在理论分析里**：我们把整棵树上所有 $1 + N_{\mathrm{sub}}$ 个节点的子块调度 $(\sigma_0, \dots, \sigma_{N_{\mathrm{sub}}})$ 全部独立抽出来（在脑海中同时在同一个函数 $f$ 上跑完所有分支——未被选中的分支就是「鬼影分支」）。
4. 因为所有分支跑在**同一个** $1$-光滑凸函数 $f$ 上，**跨分支**的 $I_{\mathrm{block}}(c, v) \ge 0$ 与 $I_{\mathrm{sup}}(i, j) \ge 0$ 全部逐样本（pathwise）成立！
5. 用 SDP 搜出非负精确有理乘子 $\alpha_{c,v}, \beta_{i,j} \ge 0$，把所有 $\tilde p_i$ 项精确消掉，剩余二次型矩阵 $S = S_0 - \sum \mu_k M_k$ 满足：
   - 叶节点梯度坐标完全对角且 $\ge 0$；
   - 在剩余坐标上，$S_k u_k = 0$（对应线性函数退化零空间，且 $(u_k)_{\mathrm{last}} = 1$），且左上 $(m_k - 1)\times(m_k - 1)$ 主子阵有精确有理 $L D L^\top$ 分解（所有 $D_r > 0$）。
   - **高等代数核心一步**：记 $u_k = (a, 1)^\top$，对称性 + $S_k u_k = 0$ 强迫 $(x, t)^\top S_k (x, t) = (x - ta)^\top S_{\mathrm{sub}}(x - ta) = \sum_r D_r \|L_r^\top (x - ta)\|^2 \ge 0$，**直接对任意维度 $d \ge 1$ 成立！**
6. 移项后得到逐样本核心不等式（注意最关键的正号！）：
   $$\sum_{\ell \in \mathcal{L}} w_\ell C_{\mathrm{tot}, \ell}(\omega) \ge C_0(\omega) + \sum_{b=1}^{N_{\mathrm{sub}}} \underbrace{\Bigl(\mathrm{node\_prob}(b) + \sum_v \alpha_{b,v}\Bigr)}_{\lambda_b > 0} C_b(\omega).$$
7. **概率论条件期望一步收尾**：两边取期望 $\mathbb{E}_\omega$。对每个子块 $b$，它的起点 $x_{\mathrm{in}}(b)$ 只依赖于严格祖先块的调度，而 $\sigma_b$ 与所有祖先独立！对祖先取条件期望，归纳假设（对任意起点成立）直接给出 $\mathbb{E}[C_b \mid \text{ancestors}] \ge 0 \implies \mathbb{E}[C_b] \ge 0$。因为 $\lambda_b > 0$，立即推出 $\mathbb{E}[C_{\mathrm{tot}}] \ge 0$！（**根本不需要不同子块的 $C_b$ 互相独立，只需要期望的线性性！**）

---

## 白板 4：步数统计、Swap-Sym 确定性步数与 Markov 截断

1. **期望步数归纳**：拼接时观测数精确可加（$N_{\mathrm{tot}} = \sum N(B_j)$）。基例 $1 \le M < M_{\mathrm{base}}$ 用 $\lceil M \rceil$ 均分步长（$h \le 1$ 保证 $C \ge 0$ 且 $\lceil M \rceil \le K M^{1/p}$）；递归步由精确整数幂验证的成本收缩 $\sum_b \mathrm{node\_prob}(b) m_b^{1/p} < 1$ 立即推出 $\mathbb{E}[N(\sigma)] \le K M^{1/p}$。
2. **Swap-Sym（$32/25 = 1.280$）为何零拒绝采样？**  
   Branch A 的子块质量是 $(m_0, m_1, m_2)$，Branch B 是 $(m_0, m_2, m_1)$——**多重集完全一样**！加法满足交换律，所以无论每层硬币怎么掷，总观测数 $N(M)$ 是 100% 确定性常数，直接取 $M = ((T+1)/2)^{32/25}$ 补零步即可，无任何拒绝采样！
3. **Comb 树（$129/100$ 与 $13/10$）的 Markov 条件化**：  
   取 $M = ((T+1)/(2K))^p$，则 $\mathbb{E}[N] \le (T+1)/2$，Markov 给出 $\mathbb{P}(N \le T+1) \ge 1/2$。在调用梯度前拒绝采样到 $N \le T+1$，对**非负的目标函数差 $f(x_e) - f^\star \ge 0$** 做条件化（绝不是对可正可负的 $C$ 做条件化！），最多损失因子 $2$，得到 $O(L\|x_0-x^\star\|^2 (T+1)^{-p})$。

---

## 白板 5：教授/审稿人最可能问的 6 个刁钻问题与标准回答

1. **Q1：反事实鬼影分支在真实运行中根本没执行，为什么能用它们之间的插值不等式？**  
   **A**：因为目标函数 $f$ 是在抽样前固定的。我们在分析中构造一个联合概率空间，把树上所有子块都抽出来在同一个 $f$ 上求值，得到的 pathwise 不等式对每个样本 $\omega$ 成立；取期望时，左边恰好等于真实算法（只执行一条随机路径）的期望信用额 $\mathbb{E}[C_{\mathrm{tot}}]$，右边每项只需对各自祖先取条件期望。
2. **Q2：不同分支上的 $C_b$ 显然不独立（它们共享前缀 $B_0$），怎么能直接相加？**  
   **A**：期望的线性性 $\mathbb{E}[\sum \lambda_b C_b] = \sum \lambda_b \mathbb{E}[C_b]$ **不需要任何独立性**！唯一用到独立性的地方，是在求单个 $\mathbb{E}[C_b]$ 时，子块 $\sigma_b$ 独立于决定其起点 $x_{\mathrm{in}}(b)$ 的严格祖先块。
3. **Q3：把 $M$ 放大时，为什么没有低阶 $O(1/M)$ 截断误差？**  
   **A**：Lemma 2.2（及 Lean 定理 `exact_finite_M_credit_composition`）证明所有 $M$ 的一次项在拼接 $C_{\mathrm{tot}} - \sum C_b$ 时精确相消；在坐标 $\tilde y_b = y_b - y_0, \tilde g_b = M g_b, \tilde p_b = M(p_b - p_0)$ 下，所有等式与不等式关于 $M$ 严格齐次，对任意有限 $M \ge M_{\mathrm{base}}$ 精确成立。
4. **Q4：对 $N \le T+1$ 做拒绝采样时，会不会破坏 $\mathbb{E}[C \mid N \le T+1] \ge 0$？**  
   **A**：**好问题！确实不能对带符号的 $C$ 直接条件化！** 我们是先在无条件分布下用 $\mathbb{E}[C] \ge 0$ 推出无条件误差界 $\mathbb{E}[f(x_e) - f^\star] \le \frac{L\|x_0-x^\star\|^2}{2M}$，然后再对**逐点非负**的 $f(x_e) - f^\star \ge 0$ 做条件化，由 $\mathbb{E}[X \mid E] \le \mathbb{E}[X]/\mathbb{P}(E)$ 得界。
5. **Q5：你的证书依赖浮点数 SDP 求解器吗？**  
   **A**：**完全不依赖！** SDP 求解器（Clarabel）仅用来“找答案”；证明正确性只依赖精确有理数证书 JSON，已由纯标准库零浮点 Python 脚本、从原始定义展开且残差严格为 `0/1` 的 $\mathbb{Q}^3$ 独立验证器，以及**纯内核 `Lean 4.37.1`（`by decide`，零 `native_decide`，零 `sorry`，零 Mathlib）**三重独立核验。
6. **Q6：这能否推到确定性自适应梯度下降？**  
   **A**：确定性自适应禁止使用跨分支鬼影不等式（但允许在节点 $b$ 处根据已观测历史构造判别量 $H$ 并把剩余矩阵拆成 $S_A, S_B \succeq 0$）。我们初步尝试已把无锚点自适应超越幅度提升 $10\times$（$1.27165 \to 1.2725$），而突破 $51/40$ 的确定性自适应多块 SDP 仍是令人兴奋的开放问题。
