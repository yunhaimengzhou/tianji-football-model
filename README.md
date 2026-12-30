# 天机足球概率校准模型（Tianji Football Probability Calibration Model）

> **项目定位**：面向足球比赛（含中国竞彩与国际参考盘）的**开源概率校准与数据采集工具**，不是“稳赢推荐器”。  
> 竞彩返还率约 88%（单关抽水约 12%，串关抽水复利放大），长期数学期望为负。本项目旨在提供透明的赔率去水校准、双源对比、历史回测框架与持续快照采集管道，供量化分析与学习研究使用。

---

## 核心特性

1. **离线回测与消融框架（`training/`）**
   - 覆盖 **38 个全球俱乐部联赛**（`football-data.co.uk` 2016–2026，共计 **125,863 场**）及国家队 Elo 降级模型（16,512 场）。
   - 严格按时间切分（2026-01-01 前训练，2026 年测试），完整提供 v1（五大联赛）→ v2（38 联赛）→ v3（特征分层消融 + 十年/五年衰减对比 + 集成）→ v4（清洗后残差校准，滚动原点验证）的可复现脚本与报告（见 [docs/backtest_report.md](docs/backtest_report.md) 与 [docs/training_report_v4.md](docs/training_report_v4.md)）。
2. **零依赖实时概率看板与快照采集服务（`panel_server.py`）**
   - 仅使用 **Python 3 标准库**（无需显卡、无需第三方依赖、不含任何密钥），开箱即跑。
   - 自动采集在售竞彩五玩法 SP（胜平负 / 让球 / 比分 / 总进球 / 半全场）与 ESPN / DraftKings 参考盘，每 10 分钟写入 `snapshots.jsonl` 与 `signals.jsonl`（500MB 按时间戳归档不覆写），并支持自动赛果结算账本。
   - 3 项盘采用加法去水修正热门-冷门偏差（FLB），多项盘（比分/总进球/半全场）采用乘法归一避免地板失真；纯模型概率（`modelProbsRaw`）与信号修正并行留档，不改写主推星级与评级。
   - 后台影子数据源共 14 个：竞彩 SP 五玩法、ESPN 参考盘、ESPN 近况排名积分榜、ESPN 首发伤停阵型、ESPN 新闻舆情、ESPN 直播比分事件轨迹、Open-Meteo 天气、赔率异动快照自采、同奖组合历史表、ESPN 球队技术统计、football-data.co.uk 外盘共识赔率（`extOdds`，竞彩与外盘错位）、football-data.co.uk 本赛季逐场 xG/射门/裁判滚动特征（`xgForm`）、Smarkets 交易所盘口（`exchangeOdds`）、Pinnacle 尖锐盘（`pinOdds`，竞彩与尖锐盘错位）。新源只进后台影子记录，不改主推与账本。
   - 防平提示：基准平局概率 ≥28% 的竞彩卡片标注「防平」（保险提示，不是价值信号），触发情况以 `drawGuard` 影子记录。
   - v4b 临场版影子（2026-12-21 加法基准重训）：`modelProbsV4` + `modelProbsV4Version=v4b-additive-20261221` 同场并行落快照/信号日志，面板不展示、不改主推、不转正。旧 v4 乘法基准口径错配已更正（见下），影子重新起算、旧记录不混池。
   - 三层对照（2026-12-22）：展示概率与价值差为**纯加法去水基准**；v3 因训练/推理去水口径不一致退出正式展示、冻结存档后台对照（`modelProbsV3`）；v4b 影子持续验证。三项赔率缺任一项时不出概率/评级（标「数据不全·观望」），账本结算严格 ID+日期匹配防错配，停售/开赛场次不进主推与价值榜。
   - V5.1 影子对照（2026-12-30 同步，`2026-12-30-oss13`）：零赔率动态攻防 B1 与市场 A/A1/融合 C 开赛前 6 小时同场锁定、独立影子账本结算，逐联赛 stale/健康池隔离、队名映射告警、对照分级门槛（样本不足只报进度）；系数文件不随开源版分发，缺失时如实记缺失。影子不展示、不改主推与正式账本。

---

## 离线回测摘要（2026 测试集，n = 11,303 场）

| 方案 | Log Loss | Brier Score | 命中率 | 全推 ROI（欧洲历史盘口径） |
|---|---:|---:|---:|---:|
| 基线（赔率等比去水） | 0.9992 | 0.5969 | 51.3% | -5.0% |
| v3 B 层（v2 基础特征） | 0.9991 | 0.5967 | 51.2% | -5.2% |
| v3 C 层（+ 射门 xG 代理） | 0.9990 | 0.5966 | 51.2% | -5.2% |
| v3 D 层（+ 战意 / 连客） | 0.9989 | 0.5966 | 51.2% | -5.2% |
| 纯泊松进球模型 | 1.0468 | 0.6292 | 47.3% | -7.2% |
| v3 集成（含开→收盘变化*） | 0.9968 | 0.5953 | 51.4% | -4.5% |
| 旧 v4 临场版（乘法基准，已更正） | 0.9929 | — | — | 不报 |
| 收盘乘法去水基线（同子集） | 0.9936 | — | — | — |
| 0 参数收盘加法去水（同子集） | 0.9927 | — | — | — |
| v4b 加法基准重训（2023–2026 滚动原点） | 0.9926 | — | — | 不报 |

> **重要方法论警示**：  
> - `*` v3 中 `open→close` 赔率变化层若按开盘价结算存在前瞻时序陷阱，按收盘价近似结算后正 ROI 消失（详见 [docs/backtest_report.md](docs/backtest_report.md)）。  
> - 离线历史数据为欧洲市场均价（返还率约 92%~94%），与中国竞彩 SP（返还率约 88%）存在口径与分布差异。线上服务定位为**概率校准与数据积累工具**，须待积累足够真实竞彩对齐快照后再重训校准层。

---

## 目录结构

```text
tianji-football-model/
├── panel_server.py              # 零依赖实时采集与概率校准看板（Python 3 标准库）
├── training/                    # 离线训练与回测脚本（依赖 numpy / pandas）
│   ├── train_v1.py              # 五大联赛基线与多分类逻辑回归
│   ├── train_v2.py              # 38 联赛扩覆盖
│   ├── train_v3.py              # 增强层消融 + 十年对比 + 集成
│   ├── train_v4.py              # 清洗 + 残差校准 + 滚动原点验证
│   └── national_team.py         # 国家队 Elo 概率模型
├── models/                      # 导出的模型系数与历史回测指标
│   ├── model_coefficients.json
│   ├── model_coefficients_v4.json
│   ├── model_coefficients_v4b.json
│   ├── results_v1.json
│   ├── results_v2.json
│   ├── results_v3.json
│   └── results_national.json
├── docs/
│   ├── backtest_report.md       # v1/v2/v3 完整回测报告与局限分析
│   ├── training_report_v4.md    # v4 报告（结论已更正，见文首）
│   ├── training_report_v4b.md   # v4b 加法基准重训报告
│   └── changelog.md             # 版本演进与后续排期
├── requirements.txt             # 离线训练依赖
├── .gitignore
└── LICENSE
```

---

## 快速开始

### 1. 启动实时概率看板（零依赖）

需要 Python 3.10+：

```bash
python3 panel_server.py
```

默认监听 `http://127.0.0.1:8080`（安全本地绑定）。支持通过环境变量自定义：

| 环境变量 | 默认值 | 说明 |
|---|---|---|
| `HOST` | `127.0.0.1` | 监听地址（公网部署建议保持 `127.0.0.1` 并置于 Nginx/Caddy 反向代理后） |
| `PORT` | `8080` | 监听端口 |
| `DATA_DIR` | `./data` | 缓存、快照（`snapshots.jsonl` / `signals.jsonl`）与账本目录 |
| `ADMIN_TOKEN` | *(空)* | 若设置，调用 `POST /api/refresh` 需携带请求头 `X-Admin-Token` |
| `REFRESH_COOLDOWN_SEC` | `60` | 手动刷新接口最小冷却秒数，防止高频刷新放大 |

示例：

```bash
HOST=0.0.0.0 PORT=8080 ADMIN_TOKEN=your-secret-token python3 panel_server.py
```

### 2. 复现离线训练与回测

```bash
pip install -r requirements.txt
```

原始历史数据未包含在仓库中（体积 >50MB），可从公开免费源下载后放到 `training/` 对应目录：
- 俱乐部主联赛：`https://www.football-data.co.uk/mmz4281/{赛季}/{联赛}.csv`（如 `2526/E0.csv`，重命名为 `{赛季}_{联赛}.csv` 放入 `training/data/`、`training/data_v2/`、`training/data_old/`）
- 俱乐部额外联赛：`https://www.football-data.co.uk/new/{代码}.csv`（放入 `training/extra/`）
- 国家队赛果：`https://raw.githubusercontent.com/martj42/international_results/master/results.csv`（保存为 `training/international_results.csv`）

运行训练脚本：

```bash
cd training
python3 train_v1.py
python3 train_v2.py
python3 train_v3.py
# 清洗数据集：dataset_v3.csv -> dataset_v4_clean.csv（剔22行脏数据+加法去水重算）
python3 clean_dataset_v4.py --in data/dataset_v3.csv --out data/dataset_v4_clean.csv
# v4b 重训：数据目录需含 dataset_v4_clean.csv 与 data_old/、data_v2/ 原始 CSV
TIANJI_MODEL_DATA_DIR=data python3 train_v4.py --check-only   # 数据校验（硬断言）
TIANJI_MODEL_DATA_DIR=data python3 train_v4.py --out-dir .
# 晋级门禁冒烟（输入须含 match_id/settled/isPreCutoff，去重+独立比赛日校验）
python3 gate_smoke.py
# 数据质量统计（缺失/重复/错配/采集成功率，只读）
python3 data_quality.py --data-dir ../data
python3 national_team.py
```

---

## 已知局限与后续排期

- **数据清洗与重训（2026-12-19 清洗，2026-12-21 更正重训）**：原始 125,863 行剔除 22 行脏数据，清洗后 125,841 行。旧 v4 临场版 log loss 0.9929 的对比基线是乘法去水（0.9936），即**胜乘法去水、负于加法去水**（0 参数收盘加法去水 0.9927）；以真实收盘赔率加法去水为基准重训 v4b 后 pooled 0.99261，相对纯加法增益 95% CI 含零，**无已证明增量**，move 特征消融无增量。v4b 仅进影子并行记录（版本标记 `v4b-additive-20261221` 重新起算），不替换现模型。详见 [docs/training_report_v4b.md](docs/training_report_v4b.md)。
- **真实竞彩评测闭环**：待在线快照攒够足够真实竞彩 SP + 赛果样本后，建立自动化 Log Loss / ECE / CLV（Closing Line Value）离线评测管道。
- **更多详细说明**见 [docs/changelog.md](docs/changelog.md) 与 [docs/backtest_report.md](docs/backtest_report.md)。

---

## 免责声明与开源协议

本项目仅用于**概率建模、统计校准与数据分析研究**，不构成任何投注建议。体育彩票存在明确返还率折损，请理性看待概率模型并严格遵守所在地法律法规（未满 18 周岁不得购彩）。

本项目基于 [MIT License](LICENSE) 开源。
