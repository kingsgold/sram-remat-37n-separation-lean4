# S08 r07_pi：部分复制和读取顺序

[数学说明与范围](PROOF.md) · [四段输入图](examples/graph.json) · [只搬一字节](examples/prefix_7743.json) · [同容量整块对照](examples/whole_7743.json)

从 `s08_sat_sram_remat_opt` 项目根目录执行：

```bash
bash r07_pi/replay.sh
```

需要 Linux、Python 3、已安装的 Lean 4.36.0 和项目指定的 `drat_check`。默认绑 CPU 22，可通过 `REPLAY_CPU` 换为本机另一个单核；内核重放固定 CPU 0。各步骤串行，地址空间上限 3 GiB，编译和内核重放每进程最多 22 CPU 秒。使用本地工具链和冻结输入，不下载依赖、不提交云作业、不启动求解搜索。

## 核对路径

1. [seal.py](seal.py) 从历史锁逐层核对 862 项对象。只运行 `check`，不要重新冻结或执行旧轮次的写回入口。
2. [replay.py](lead_audit/replay.py) 收集证据清单并运行破坏性对照。[prior.py](lead_audit/prior.py) 只调用旧版非写回检查，覆盖 r01–r06。
3. [cold.py](lead_audit/cold.py) 核对导入链、源码和声明清单，建立没有开发对象的独立目录。[cold.sh](lean/cold.sh) 从 `Init` 逐模块编译，再串行运行 `taskset -c 0 lake env leanchecker -v`。核对每个声明的公理依赖和逐模块重放记录。
4. [Emit.lean](lean/Emit.lean) 只负责导出数据。没有证明模块导入它，导出的数据也不参与证明。它从已检查的 `Scene` 取出地址、寿命、字节数及命令。[machine.py](lead_audit/machine.py) 不导入 [样例生成器](examples.py)，逐条还原读边、活跃地址与逻辑字节序列，并比对固定的四段文件。
5. 首次成功产生 `lead_audit/audit_r07_pi.json`，后续运行或失败只新增有时间标记的回执。核对当次退出码、`all_passed`、模块和公理清单、`physical`、`negative_controls`、历史保护和残留字段。开发目录不算冷审。

## 如何读证书

- [执行模型](lean/Scatter.lean) 和 [有序输入约束](lean/Wire.lean) 中，`j` 是菱形段号，`s0…s3` 是段内核心号。`Block.pos` 可作版本标识；实际位置由 `loc` 给出。
- [下界](lean/Obstruction.lean) 从源区间覆盖了哪些余数列计费。[逐字节容量计数](lean/Capacity.lean) 和 [读取时刻证明](lean/Readback.lean) 不把闲置的分散版本当成连续区间。
- [分段预算](lean/Supply.lean)、[整块和重算预算](lean/Threshold.lean)、[顺序读等价与混合带突破](lean/Separation.lean) 是结论入口。`Feasible` 表示两个**上限同时**满足。
- 每条 `instances.jsonl` 记录为 `[类型, 总容量, 行表, 复制表]`。类型 `0/1/2/3` 依次为混合带、临界带前缀、整块和无搬移。行是 `[节点号, 出生, 末拍, 复制拍, 块长, 旧占地起点, 新占地起点]`，命令是 `[节点号, 时刻, 源, 长度, 目的]`。这里地址相对固定输入页之后的后缀。
- [examples](examples/) 里的 JSON 则用**绝对字节地址**。`read` 的每个输入都是有序的 `[起点, 长度]` 列表。`move` 先写目的再释放源前缀。验证器给每个 `(生产者, 逻辑索引)` 分配不同的非零标记；只核对空闲字节或地址范围，无法检出反序读取。`graph.json` 中单次执行限制只用于复核这些正例，不限制下界证明中的重算次数。
