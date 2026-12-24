Permutation Parity Bias | 排列中的奇偶偏差

Asymptotic Enumeration, Gaussian Fluctuations, and Parity Bias in Restricted Random Permutations

受限随机排列中的渐近计数、高斯波动与奇偶偏差

English | 简体中文

---

English

1. Overview

This repository presents an AI-generated mathematical research project in enumerative and probabilistic combinatorics.

The research investigates permutations consecutively avoiding the patterns 123, 132, and 312, referred to as Class 10 permutations in Igor Kleiner's classification.

The primary objective is to investigate the asymptotic enumeration, statistical fluctuations, and parity-dependent probability distributions of these restricted permutations.

2. Research Background and Reference

This research builds upon the classification and enumeration of consecutive pattern-avoiding permutations studied by Igor Kleiner in the following paper:

Igor Kleiner — Asymptotic Popularities of Consecutive Patterns in Permutations

https://arxiv.org/abs/2612.19116

The present manuscript explores potential extensions of this work concerning Class 10 permutations, particularly their asymptotic behavior, central fluctuations, local probability distributions, and parity bias.

This repository represents an independent, AI-generated research effort. It does not imply collaboration with or endorsement by the original author.

3. Main Results

The manuscript presents proposed mathematical results on:

- Multiplicative asymptotic enumeration formulas.
- Gaussian fluctuations and central limit theorems.
- Parity-sensitive local limit theorems.
- Quantitative characterization of parity bias.
- Precise bounds on the limiting parity probability.
- A sharp cutoff for the same-parity probability falling permanently below 40%.

One particularly interesting phenomenon investigated in the manuscript is the coexistence of an approximately Gaussian distribution at the global scale and a persistent parity-dependent difference between adjacent integer probabilities at the local scale.

4. Repository Contents

File| Description
"class10_parity_EN.pdf"| English research manuscript
"Class10_Lean_Report_EN.pdf"| English Lean verification report
"受限随机排列中的高斯波动与奇偶偏差.pdf"| Chinese research manuscript
"Lean形式化验证报告.pdf"| Chinese Lean verification report
"Class10.lean"| Lean formalization source code
"class10_verify.py"| Python numerical verification code

5. Mathematical Verification

The research is accompanied by two complementary verification approaches.

Lean formalization

Selected mathematical identities, recurrence relations, probability bounds, and cutoff results are accompanied by formalization code written in Lean.

Python numerical verification

The Python program provides numerical calculations, finite-case verification, and cross-checks using independent computational approaches.

Numerical evidence is not a substitute for rigorous mathematical proof. Similarly, the included Lean formalization does not establish the correctness of every theorem presented in the manuscript.

6. Research Status and AI Disclosure

This mathematical research was generated using ChatGPT.

Although selected results are accompanied by formalization and numerical verification code, the main analytical proofs have not been fully formalized or independently verified.

The manuscript has not undergone peer review. Its mathematical correctness, originality, and research priority remain subject to further examination.

The repository is made publicly available to encourage transparency, reproducibility, independent verification, and constructive academic discussion.

7. Feedback and Discussion

Mathematicians, researchers, and interested readers are welcome to contribute:

- Mathematical comments and corrections.
- Independent verification of proofs.
- Improvements to the Lean formalization.
- Computational verification and reproducibility checks.
- Relevant references and discussions of research originality.

Please use GitHub Issues to share feedback.

---

简体中文

一、项目简介

本仓库公开了一项由人工智能生成的数学研究项目，涉及计数组合学与概率组合学。

本研究主要探讨连续避免123、132和312三种模式的排列，即 Igor Kleiner 分类体系中的第10类排列（Class 10 permutations）。

研究的主要目标是探索此类受限排列的渐近计数、统计波动以及与奇偶性相关的概率分布规律。

二、研究背景与参考文献

本研究以 Igor Kleiner 关于连续模式避免排列的分类与计数研究为基础。其相关论文为：

Igor Kleiner — Asymptotic Popularities of Consecutive Patterns in Permutations（排列中连续模式的渐近流行度）

https://arxiv.org/abs/2612.19116

本研究尝试在其关于第10类排列的研究基础上进行拓展，重点探讨渐近行为、中心波动、局部概率分布以及奇偶偏差。

本仓库所公开的是一项独立的、由人工智能生成的研究工作，不代表与原论文作者存在合作关系，也不意味着获得了原作者的认可。

三、主要研究成果

论文提出了以下数学研究结果：

- 乘法型渐近计数公式。
- 高斯波动规律与中心极限定理。
- 区分奇偶性的局部极限定理。
- 奇偶偏差的定量刻画。
- 极限奇偶概率的精确界限。
- 同奇偶性概率永久低于40%的精确临界点。

论文探讨的一个值得关注的数学现象是：概率分布在宏观尺度上近似呈现高斯分布，但在微观尺度上，相邻整数对应的概率却可能因奇偶性而持续存在显著差异。

四、仓库文件说明

文件| 说明
"class10_parity_EN.pdf"| 英文版研究论文
"Class10_Lean_Report_EN.pdf"| 英文版 Lean 验证报告
"受限随机排列中的高斯波动与奇偶偏差.pdf"| 中文版研究论文
"Lean形式化验证报告.pdf"| 中文版 Lean 验证报告
"Class10.lean"| Lean 形式化证明源代码
"class10_verify.py"| Python 数值验证源代码

五、数学验证

本研究提供了两种相互补充的验证方式。

Lean 形式化验证

针对部分数学恒等式、递推关系、概率界限及临界点结果，提供了使用 Lean 编写的形式化证明代码。

Python 数值验证

通过 Python 程序进行数值计算、有限情形检验，以及不同计算方法之间的交叉验证。

数值证据不能替代严格的数学证明。同时，现有的 Lean 形式化代码也并不意味着论文中的全部定理均已得到验证。

六、研究状态与人工智能生成声明

本项数学研究由 ChatGPT 生成。

虽然部分研究结果附有形式化证明与数值验证代码，但主要解析证明尚未完成全面的形式化验证或独立验证。

论文尚未经过同行评审，其数学正确性、原创性以及研究首创权仍有待进一步审查。

公开本仓库的目的在于促进研究透明度、可复现性、独立验证以及建设性的学术交流。

七、交流与反馈

欢迎数学研究者及相关领域的爱好者参与讨论，包括：

- 提出数学意见与纠正错误。
- 对数学证明进行独立验证。
- 完善 Lean 形式化证明。
- 开展计算验证与可复现性检验。
- 提供相关研究文献及讨论研究原创性。

欢迎通过 GitHub Issues 提出意见与建议。

---

Open to verification, criticism, and academic discussion.

欢迎验证、批评与学术交流。
