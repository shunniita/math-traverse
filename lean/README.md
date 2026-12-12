# Lean 検証台帳

ルートの [README](../README.md#lean-4-で証明を検証する) に検証コマンドがあります。Lean は v4.37.0-rc2 を使います。mathlib は [リンデマン・ワイエルシュトラスの定理を収録したコミット](https://github.com/leanprover-community/mathlib4/tree/89cf8dfb1c1dc901be710dc9a08a3494086b83f1) に固定しています。

各行はその章のどこまでを検証したかを示します。「仮定」と記した段階は Lean の定理に前提として渡しています。公理の検査には `MathTraverse` 名前空間の非公開の補題や Lean が自動生成した定理宣言も含みます。検査件数と本文の定理数は異なります。

2026年12月13日の読書版では、全112章に対応する証明をビルドしました。公理を調べた定理宣言は2,239件で、このうち838件は非公開です。さらに、弧長から定めた円周率と既存の円周率の一致、正弦の微分、余弦の微分、縦の切り口から求める円の面積、符号付き無限小数の上限の存在について、計5件の証明の依存関係を調べました。

| 原稿 | Lean ファイル | 検証した範囲 |
| --- | --- | --- |
| [0巻1章 集合](../原稿/0巻/01_集合.md) | [SetsAndMaps.lean](SetsAndMaps.lean) | §1.5 のド・モルガンの法則。集合を元ごとの所属条件で表す |
| [0巻2章 二項関係と写像](../原稿/0巻/02_二項関係と写像.md) | [SetsAndMaps.lean](SetsAndMaps.lean) | §2.2 の同値類による分割、§2.4 の像と逆像の性質、§2.6 の合成の結合法則、§2.7 の逆写像の存在・一意性 |
| [0巻3章 論理と証明](../原稿/0巻/03_論理と証明.md) | [Logic.lean](Logic.lean) | §3.3 の対偶との同値、§3.5 の全称・存在の否定 |
| [0巻4章 自然数](../原稿/0巻/04_自然数.md) | [NaturalNumbers.lean](NaturalNumbers.lean) | §4.2 の後者の性質と帰納法、§4.3 の原始再帰の存在と一意性、§4.4 の左零元と 1 の加法、§4.5 の 1+1=2、§4.6 の自然数体系の同型 |
| [0巻5章 自然数の表し方](../原稿/0巻/05_自然数の表し方.md) | [NaturalRadix.lean](NaturalRadix.lean) | §5.2・§5.6 の位取り表記。底が 2 以上なら繰り返し割り算の商は真に減少し、得られる桁列は一意で、その桁列から元の数を復元できる。内部表現は下位桁から並べ、0 は空列とする |
| [1巻1章 自然な数](../原稿/1巻/01_自然な数.md) | [CountingTechniques.lean](CountingTechniques.lean) · [NaturalRadix.lean](NaturalRadix.lean) | 有限集合で個数が等しいことと全単射の存在の同値、個数が少ないことと余りの出る単射の存在の同値、位取りによる自然数の表示 |
| [1巻2章 足し算](../原稿/1巻/02_足し算.md) | [NaturalNumbers.lean](NaturalNumbers.lean) · [NaturalArithmetic.lean](NaturalArithmetic.lean) | 定理2.1〜2.7 と補題2.6'。加法による順序の定義、三分法、加法が順序を保つことを含む |
| [1巻3章 引き算](../原稿/1巻/03_引き算.md) | [NaturalArithmetic.lean](NaturalArithmetic.lean) | 定理3.1〜3.3。差を表す条件、存在と一意性、三つの計算規則 |
| [1巻4章 掛け算](../原稿/1巻/04_掛け算.md) | [NaturalArithmetic.lean](NaturalArithmetic.lean) | 定理4.1〜4.6。乗法の再帰定義、分配・結合・交換法則、非零の乗数での消去、最小元の原理 |
| [1巻5章 割り算](../原稿/1巻/05_割り算.md) | [NaturalDivision.lean](NaturalDivision.lean) | 定理5.1〜5.4。割り切れる場合の商の一意性、商と余りの存在・一意性、最小公倍数の性質、余りを取る前後の公約数の一致 |
| [1巻6章 比](../原稿/1巻/06_比.md) | [NaturalRatio.lean](NaturalRatio.lean) | たすき掛けが同値関係であること、定理6.1 の最簡比の存在・一意性、定理6.2 の非零の場合。最大公約数の存在は余りに関する帰納法で示す |
| [1巻7章 分数と小数](../原稿/1巻/07_分数と小数.md) | [Fractions.lean](Fractions.lean) · [DecimalExpansion.lean](DecimalExpansion.lean) | §7.2 の同値類と既約分数、定理7.1 の演算法則、§7.5 の自然数の埋め込み、定理7.2 の稠密性、定理7.4 の周期上限、定理7.5 の筆算の一意性 |
| [1巻8章 負の数](../原稿/1巻/08_負の数.md) | [Integers.lean](Integers.lean) · [SignedFractions.lean](SignedFractions.lean) | 自然数の組から作った整数と Lean 標準の整数との対応、定理8.1、差の存在・一意性、乗法の演算法則と符号、定理8.2。§8.6 の符号付き分数の同値類、加法・乗法・逆元 |
| [1巻9章 無理数と実数](../原稿/1巻/09_無理数と実数.md) | [Irrationality.lean](Irrationality.lean) · [RealNumbers.lean](RealNumbers.lean) · [DecimalReals.lean](DecimalReals.lean) · [DecimalCompleteness.lean](DecimalCompleteness.lean) · [DecimalArithmetic.lean](DecimalArithmetic.lean) | 定理9.1〜9.5。平方根の無理性、末尾9の繰り上がり、稠密性とアルキメデス性、有理数と循環小数の同値、桁ごとの上限構成。構成定理9.A の四則の一致、有理数の埋め込み、体の演算と順序の両立 |
| [1巻10章 複素数](../原稿/1巻/10_複素数.md) | [ComplexPairs.lean](ComplexPairs.lean) | §10.2 の対による構成、定理10.1 の演算法則・逆元の存在、定理10.2 の四則と両立する順序の不存在 |
| [1巻11章 整数論](../原稿/1巻/11_整数論.md) | [Primes.lean](Primes.lean) · [Diophantine.lean](Diophantine.lean) | §11.1 の補題11.1、定理11.2〜11.3、補題11.4、定理11.5。§11.3 のベズーの等式、解の存在条件、全整数解の表示 |
| [1巻12章 整数の武器庫](../原稿/1巻/12_整数の武器庫.md) | [IntegerTechniques.lean](IntegerTechniques.lean) | 平方の4・8を法とする剰余、積の付値、奇素数の LTE、無限降下法、ヴィエタ・ジャンピング、位数によるメルセンヌ数の素因数の条件 |
| [1巻13章 フェルマーの最終定理](../原稿/1巻/13_フェルマーの最終定理.md) | [FermatExponents.lean](FermatExponents.lean) | 定理13.2 の無限降下法による四乗の和の非存在、指数3・4の場合、一般の場合を奇素数の指数に還元すること |
| [2巻1章 図形のはじまり](../原稿/2巻/01_図形のはじまり.md) | [Geometry.lean](Geometry.lean) · [ModelAngles.lean](ModelAngles.lean) · [ParallelAngles.lean](ParallelAngles.lean) | 定理1.1 の角度計算。座標模型で、指定した半平面と角度での半直線上の同距離の点の存在と一意性、角の加法と補角、SAS の合同条件、平行線の存在と一意性 |
| [2巻2章 角と平行線](../原稿/2巻/02_角と平行線.md) | [ParallelAngles.lean](ParallelAngles.lean) | 座標模型で定理2.1〜2.4、系2.5、定理2.6、系2.7 の対頂角、外角、錯角と平行の同値、平行線の推移性、三角形の内角和 |
| [2巻3章 三角形](../原稿/2巻/03_三角形.md) | [Geometry.lean](Geometry.lean) · [CoordinateGeometry.lean](CoordinateGeometry.lean) · [ModelAngles.lean](ModelAngles.lean) · [TriangleGeometry.lean](TriangleGeometry.lean) | 座標模型で定理3.1〜3.3 と3.5 の合同と二等辺三角形、定理3.10 の垂線の足と距離の平方での最短性、定理3.11〜3.14 の比例・相似・中点連結、定理3.15 の角の二等分線、定理3.16・3.17 のメネラウスとチェバ。定理3.11 の第二段に当たる稠密性の議論（有理数比での比例、射影が順序を保つこと、比を挟む点の稠密性を仮定） |
| [2巻4章 円と角](../原稿/2巻/04_円と角.md) | [CircleGeometry.lean](CircleGeometry.lean) | 座標模型で定理4.1〜4.5 の直線と円の共有点、弦の垂直二等分線、外接円の存在と一意性、接線と二等分線。定理4.6〜4.10 の円周角とその逆、接弦定理、内接四角形の対角の和とその逆 |
| [2巻5章 面積と体積](../原稿/2巻/05_面積と体積.md) | [PlaneArea.lean](PlaneArea.lean) · [IntegralCalculus.lean](IntegralCalculus.lean) | 定理5.2 の長方形の面積、系5.3〜5.5 の三角形・平行四辺形・台形の面積。拡大に伴う三角形の面積の変化と、底辺上の点で分割したときの加法性。定理5.8・5.9 の角柱・角錐、円・球については、切り口の長さや面積を表す関数の積分計算 |
| [2巻6章 ピタゴラスの定理ふたたび](../原稿/2巻/06_ピタゴラスの定理ふたたび.md) | [Geometry.lean](Geometry.lean) · [CoordinateGeometry.lean](CoordinateGeometry.lean) | 定理6.1 の相似による証明で二つの補助三角形に AA を適用する部分（二角相等から辺の比が出ることと、垂線の足が斜辺の内部にあることを仮定）と、面積による証明の代数計算（分割した領域の面積の等式を仮定）。座標模型での三平方と直交の同値 |
| [2巻7章 三角比](../原稿/2巻/07_三角比.md) | [ModelAngles.lean](ModelAngles.lean) · [CircleGeometry.lean](CircleGeometry.lean) | 座標模型で §7.3 の対辺と正弦の比が外接円の直径に等しいこと、§7.4 の余弦定理、§7.5 の行列式で表した面積の公式 |
| [2巻8章 作図](../原稿/2巻/08_作図.md) | [CircleGeometry.lean](CircleGeometry.lean) · [GeometricConstructions.lean](GeometricConstructions.lean) · [ConstructiblePoints.lean](ConstructiblePoints.lean) · [ConstructibleArithmetic.lean](ConstructibleArithmetic.lean) · [RegularPolygons.lean](RegularPolygons.lean) · [Transcendence.lean](Transcendence.lean) | 定理8.1 の二円の交点とその対称性。三種類の交点操作と、座標が次数 `2 ^ k` の体に入ること。四則と平方根で与えた点の作図。ガウス・ワンツェルの定理と正十七角形の全頂点を作図できること。立方体倍積、60度の三等分、円の正方化の作図不能性 |
| [2巻9章 立体幾何](../原稿/2巻/09_立体幾何.md) | [SpatialGeometry.lean](SpatialGeometry.lean) | 内積空間で定理9.1 の二方向との直交から平面全体との直交を導き、定理9.2 の三垂線を計算。定理9.4 では角欠損とオイラー標数の式から五つの候補と頂点・辺・面の数を決定 |
| [2巻10章 幾何の武器庫 初等編](../原稿/2巻/10_幾何の武器庫_初等編.md) | [ClassicalGeometry.lean](ClassicalGeometry.lean) | 定理10.1 の方べきと接線・割線、中心が非共線な三円の根心。定理10.2 のトレミー、§10.3 の二等分線の長さの式と等号条件、底辺を単位線分に置いた定理10.4 のシムソン線とその逆、定理10.5 の九点円、オイラー線上で外心から垂心へ向かうベクトルの 1/3 が重心、1/2 が九点円の中心までの変位になること、定理10.6 のスチュワートと中線 |
| [2巻11章 幾何学の地平](../原稿/2巻/11_幾何学の地平.md) | [NonEuclideanGeometry.lean](NonEuclideanGeometry.lean) | 球面の八分の一を占める三角形の三つの直角と、外角が離れた内角に等しいこと。境界に直交する円の中心の条件と、円板内の二点を通る場合の存在・一意性の条件。ポアンカレ円板の半径方向の長さ、境界での発散、メビウス変換による線素の保存 |
| [3巻1章 座標の発明](../原稿/3巻/01_座標の発明.md) | [CoordinateGeometry.lean](CoordinateGeometry.lean) · [RealGeometry.lean](RealGeometry.lean) · [ModelAngles.lean](ModelAngles.lean) | §1.2 の中点座標・距離の性質、定理1.2 の直線の存在・一意性、§1.5 の平面分離の計算、§1.6 の行列式が非零の場合の交点、§1.7 の三角不等式と座標模型での SAS。角の定義には内積と逆余弦を使い、本文の半円の目盛りからの導出は対象外 |
| [3巻2章 二次曲線](../原稿/3巻/02_二次曲線.md) | [ConicGeometry.lean](ConicGeometry.lean) | §2.1〜2.3 の放物線・楕円・双曲線の焦点条件と標準形の同値。§2.4 の離心率による表示、回転による交差項の消去と判別式の不変性 |
| [3巻3章 媒介変数表示と極座標](../原稿/3巻/03_媒介変数表示と極座標.md) | [ParametricCurves.lean](ParametricCurves.lean) · [MultivariableCalculus.lean](MultivariableCalculus.lean) | 極座標での点の表示、原点を通る円と二次曲線の極方程式。サイクロイドの座標の微分、一弧の速さと高さを用いた弧長・面積の積分の計算 |
| [3巻4章 幾何ベクトル](../原稿/3巻/04_幾何ベクトル.md) | [GeometricVectors.lean](GeometricVectors.lean) · [SpatialGeometry.lean](SpatialGeometry.lean) | 矢印を平行移動で同一視した商と変位の対応、変位の加法、内積の余弦による表示、内分点と重心、平行の行列式による判定、外積の直交性とノルムの平方の恒等式 |
| [3巻5章 行列と一次変換](../原稿/3巻/05_行列と一次変換.md) | [PlanarTransforms.lean](PlanarTransforms.lean) | 行列の列と基底の像、直線上の点の像、行列の積と合成、回転による距離の保存、定理5.1 の2行2列の逆行列。三角形の符号付き面積は行列式倍になり、面積はその絶対値倍になる |
| [3巻6章 複素数平面](../原稿/3巻/06_複素数平面.md) | [ComplexPolar.lean](ComplexPolar.lean) | 実部・虚部による回転拡大の計算、定理6.1 の極形式の積と定理6.2 のド・モアブルの定理。§6.5 の非零の複素数の相異なる `n` 個の `n` 乗根と、右辺が零の場合の解の一意性。1 の `n` 乗根を一つの根の累乗で表示すること |
| [3巻7章 四元数と空間の回転](../原稿/3巻/07_四元数と空間の回転.md) | [QuaternionRotations.lean](QuaternionRotations.lean) | 定理7.1 の積の実部・ベクトル部。定理7.2 の回転を成分で表示し、軸の固定、ノルムの保存、符号を反転しても作用が等しいことと合成を確認 |
| [3巻8章 幾何の武器庫 解析編](../原稿/3巻/08_幾何の武器庫_解析編.md) | [CircleInversion.lean](CircleInversion.lean) | §8.1 の二点からの等距離条件と垂直二等分線の座標式。§8.3 の距離積と対合。§8.4 の中心を通るアフィン部分空間の像、垂直二等分線と中心を通る円の対応、中心を通らない円の像の中心・半径。微分が接ベクトルのなす無向角を保つこと |
| [4巻1章 関数とグラフ](../原稿/4巻/01_関数とグラフ.md) | [FunctionGraphs.lean](FunctionGraphs.lean) | 縦線判定と関数のグラフの同値、グラフの平行移動、逆関数のグラフの対角線に関する対称性 |
| [4巻2章 一次関数と二次関数](../原稿/4巻/02_一次関数と二次関数.md) | [Quadratics.lean](Quadratics.lean) | 定理2.1 の平方完成、定理2.2 の解の公式、定理2.3 の根の差の平方。解の公式は判別式の平方根を、根の差の式は根と係数の関係を仮定する |
| [4巻3章 多項式と方程式](../原稿/4巻/03_多項式と方程式.md) | [PolynomialEquations.lean](PolynomialEquations.lean) | 定理3.1〜3.8 の除法、剰余と因数、既約分解、有理根、アイゼンシュタインの判定、対称式と二項定理。§3.6 の根と係数の関係、§3.8 の三次方程式の変数変換とカルダノの条件、§3.10 の重複度を含めた複素根の個数 |
| [4巻4章 有理関数と無理関数](../原稿/4巻/04_有理関数と無理関数.md) | [FunctionGraphs.lean](FunctionGraphs.lean) | 一次分数関数の平行移動・水平漸近線・逆関数、平方根の方程式で二乗後の負の解を除くこと |
| [4巻5章 指数関数](../原稿/4巻/05_指数関数.md) | [ElementaryFunctions.lean](ElementaryFunctions.lean) | 有理指数の上限が実指数のべきと一致すること、増加・減少、`n` 乗根の極限。指数法則、値域が正の実数全体になること、双曲線関数の平方の恒等式 |
| [4巻6章 対数関数](../原稿/4巻/06_対数関数.md) | [ElementaryFunctions.lean](ElementaryFunctions.lean) | 指数と対数の逆関係、定理6.1・6.2 の対数法則と底の変換。底が1より大きい場合の両端での極限、`2 ^ 100` の十進桁数 |
| [4巻7章 三角関数](../原稿/4巻/07_三角関数.md) | [ElementaryFunctions.lean](ElementaryFunctions.lean) · [ArcComparison.lean](ArcComparison.lean) | §7.2 の弧度法と標準三角関数の対応、§7.5 の倍角と半角の公式 |
| [4巻8章 関数方程式](../原稿/4巻/08_関数方程式.md) | [FunctionalEquations.lean](FunctionalEquations.lean) · [Dalembert.lean](Dalembert.lean) | 定理8.1・8.2 の有理数での値と連続な加法関数の特徴づけ。§8.4 の指数・対数・べきの特徴づけと、ダランベールの方程式の連続解が零関数・余弦・双曲余弦に限られること |
| [4巻9章 多項式による近似](../原稿/4巻/09_関数を多項式で近似する.md) | [TaylorSeries.lean](TaylorSeries.lean) | 指数・正弦・余弦のマクローリン展開、正弦の五次近似の誤差上界、`sin 0.3` の原稿の数値と誤差 |
| [4巻10章 複素関数](../原稿/4巻/10_複素関数への入口.md) | [Euler.lean](Euler.lean) | 複素指数関数の級数の全平面での収束、加法公式、実数上で実指数関数に一致すること |
| [4巻11章 オイラーの公式と等式](../原稿/4巻/11_オイラーの公式と等式.md) | [ComplexPairs.lean](ComplexPairs.lean) · [Euler.lean](Euler.lean) · [ArcComparison.lean](ArcComparison.lean) | `i` の累乗の周期、§11.2 の指数級数の偶数項・奇数項への分割と単位円上の点との対応、§11.3 の半円弧の終点 `(-1, 0)` を使ったオイラーの等式 |
| [4巻12章 複素解析](../原稿/4巻/12_複素解析の風景.md) | [ComplexAnalysis.lean](ComplexAnalysis.lean) | コーシー・リーマンの関係式、共役の複素微分不可能性、円でのコーシーの積分定理と積分公式、正則関数の解析性、リウヴィルの定理、ローラン展開の各べきの周回積分、ジューコフスキー変換による単位円の像 |
| [5巻1章 数列](../原稿/5巻/01_数列.md) | [Sequences.lean](Sequences.lean) | 等差・等比数列の一般項と和、整数・平方・立方の和と階差の望遠鏡和。部分分数に分ける有限和の例。添字は0から始める |
| [5巻2章 数列の一般項の武器庫](../原稿/5巻/02_数列の一般項の武器庫.md) | [Sequences.lean](Sequences.lean) | §2.1 の不動点を使う一階漸化式、実数の異なる二根または零でない重根を持つ二階漸化式の一般項。フィボナッチの一般項と隣接項の比の極限 |
| [5巻3章 極限](../原稿/5巻/03_極限.md) | [Limits.lean](Limits.lean) | ε-N による定義、定理3.1〜3.6 の一意性・有界性・演算・大小・はさみうち・単調収束、系3.7 の区間縮小、定理3.8〜3.9 の収束部分列とコーシー列 |
| [5巻4章 関数の極限と連続性](../原稿/5巻/04_関数の極限と連続性.md) | [FunctionLimits.lean](FunctionLimits.lean) · [TaylorSeries.lean](TaylorSeries.lean) | ε-δ による定義と数列による特徴づけ、連続関数が収束を保つこと、二分した区間の縮小による中間値の定理、閉区間での最大値・最小値。§4.6 の具体的なワイエルシュトラス関数の連続性と各点での微分不能性は mathlib の定理を適用 |
| [5巻5章 弧長とπ](../原稿/5巻/05_弧長とπ.md) | [ArcLength.lean](ArcLength.lean) · [GeometricSine.lean](GeometricSine.lean) · [SineLimit.lean](SineLimit.lean) · [ArcComparison.lean](ArcComparison.lean) | 内接折れ線による弧長の加法性と拡大縮小、半円弧の長さの存在、円周 `2πr`、四分円以下の弧長と接線・弦の比較。`sin x ≤ x ≤ tan x` と弧長で定義した正弦の比の両側極限。円周率と、全実数に周期拡張した単位円上の点の両座標が mathlib の値と一致すること |
| [5巻6章 級数](../原稿/5巻/06_級数.md) | [Series.lean](Series.lean) · [SeriesRearrangement.lean](SeriesRearrangement.lean) · [Basel.lean](Basel.lean) | 部分和による収束の定義、定理6.1〜6.6、交代調和級数の条件収束、定理6.7 の絶対収束と条件収束の並べ替え。補題6.9 の余接の有限和と、定理6.8 のバーゼル問題 |
| [5巻7章 微分](../原稿/5巻/07_微分.md) | [Derivatives.lean](Derivatives.lean) | 差商の極限と微分の同値、定理7.1 の連続性、自然数乗の微分、定理7.3〜7.5 の極値・ロル・平均値。導関数がゼロのときの定数性、導関数の符号による増加と大きさによるリプシッツ評価 |
| [5巻8章 いろいろな関数の微分](../原稿/5巻/08_いろいろな関数の微分.md) | [TrigDerivatives.lean](TrigDerivatives.lean) · [DifferentiationRules.lean](DifferentiationRules.lean) | 積・商・合成と局所逆関数の微分。弧長で得た極限から正弦と余弦を微分し、正接、逆三角関数、指数・対数・べきの公式も検証。指数の差商の単調性と極限、底の一意性、べき・指数・正弦の高次導関数 |
| [5巻9章 eの正体](../原稿/5巻/09_eの正体.md) | [Exponential.lean](Exponential.lean) · [Transcendence.lean](Transcendence.lean) | 定理9.1〜9.3 の複利の単調性と上界、複利極限と階乗級数の一致。定理9.4 の微分方程式の解、階乗級数の余りの評価と定理9.5 の無理数性。§9.5 の `e` と `π` の超越性 |
| [5巻10章 積分](../原稿/5巻/10_積分.md) | [IntegralCalculus.lean](IntegralCalculus.lean) | 定理10.2 の判定（下和が上和以下であることと、共通の細分の存在を仮定）。定理10.3 の連続関数では、標本点付きリーマン和が区間積分に近づき、下和の上限と上和の下限も区間積分に一致する。定理10.5 の積分の平均値 |
| [5巻11章 微分積分学の基本定理](../原稿/5巻/11_微分積分学の基本定理.md) | [IntegralCalculus.lean](IntegralCalculus.lean) | 定理11.1 と定理11.3 の基本定理、定理11.2 の原始関数の定数差。円・球・角柱・角錐の切り口を表す関数を積分し、それぞれ `πr²`、`4πr³/3`、`Bh`、`Bh/3` を得る計算（底面積 B、高さ h） |
| [5巻12章 極限の武器庫](../原稿/5巻/12_極限の武器庫.md) | [LimitTechniques.lean](LimitTechniques.lean) | 定理12.1 の差分の比から比への収束とチェザロ平均、0/0 型の右極限でのロピタルの定理。定理12.2 の閉区間上の縮小写像と誤差評価、定理12.3 の等分割で右端を取る区分求積 |
| [5巻13章 積分の武器庫](../原稿/5巻/13_積分の武器庫.md) | [IntegrationTechniques.lean](IntegrationTechniques.lean) | 定理13.1 の反転と偶奇による対称積分、定理13.2 とウォリスの積。半角の正接による正弦・余弦の表示、無限区間での逆べきの可積分性の判定と値 |
| [5巻14章 関数列の収束とテイラー展開](../原稿/5巻/14_関数列の収束とテイラー展開.md) | [TaylorSeries.lean](TaylorSeries.lean) | 一様極限の連続性と項別積分、導関数の一様収束と一点での収束から得る項別微分。ワイエルシュトラスの M 判定法、`x ^ n` の各点収束と一様収束しないこと。ラグランジュ剰余項、指数・正弦・余弦のマクローリン級数、正弦の5次近似の誤差評価 |
| [5巻15章 微分方程式](../原稿/5巻/15_微分方程式の入口.md) | [DifferentialEquations.lean](DifferentialEquations.lean) | §15.2・15.3 の比例型と積分因子による一階線形方程式の解の表示。§15.4 の単振動でエネルギーが一定になり、初期値から正弦・余弦の係数が定まること |
| [5巻16章 多変数](../原稿/5巻/16_多変数.md) | [MultivariableCalculus.lean](MultivariableCalculus.lean) | 偏微分できても連続でない例、二階全微分の対称性、長方形でのフビニ、ガウス積分、平面の変数変換と極座標のヤコビアン。ガウス積分の値は mathlib の定理を使い、本文の同心円による挟みうちは対象外 |
| [6巻1章 場合の数](../原稿/6巻/01_場合の数.md) | [Counting.lean](Counting.lean) | 和と積の法則、順列と定理1.1 の組合せの公式、重複順列と重複組合せ。鳩の巣原理、二つと三つの有限集合の包除原理 |
| [6巻2章 そもそも確率とは](../原稿/6巻/02_そもそも確率とは.md) | [FiniteProbability.lean](FiniteProbability.lean) · [Counting.lean](Counting.lean) | 有限一様分布での事象の確率、有限分布の確率の範囲・余事象・加法定理。365日一様のモデルで22人と23人の誕生日の一致確率を計算 |
| [6巻3章 条件付き確率とベイズ](../原稿/6巻/03_条件付き確率とベイズ.md) | [FiniteProbability.lean](FiniteProbability.lean) | 有限分布での条件付けと乗法定理、独立性と条件付き確率の関係。定理3.1・3.2 の全確率とベイズ、サイコロの例。モンティ・ホール問題で常に選び直す戦略の当選確率と、司会者が公平に選ぶ場合の扉3を開けた後の条件付き当選確率 |
| [6巻4章 確率漸化式](../原稿/6巻/04_確率漸化式.md) | [ProbabilityRecurrences.lean](ProbabilityRecurrences.lean) | §4.3 の破産問題。有限回以内の確率を再帰で定義し、その極限が境界付き漸化式を満たすことを示して、公平な場合と勝率が正で公平でない場合の式を導く |
| [6巻5章 確率変数と分布](../原稿/6巻/05_確率変数と分布.md) | [ProbabilityDistributions.lean](ProbabilityDistributions.lean) | 分布関数の単調性・両端での極限・分布の一意性。二項・幾何・ポアソン分布の確率質量、二項分布のポアソン極限。指数分布の無記憶性、正規密度の正規化と正規分布の標準化 |
| [6巻6章 期待値と分散](../原稿/6巻/06_期待値と分散.md) | [FiniteExpectation.lean](FiniteExpectation.lean) | 有限分布で定理6.1 の期待値の線形性、定理6.2 の直積分布での積の期待値。定理6.3〜6.6 の分散、チェビシェフの不等式、共分散、相関係数と等号条件 |
| [6巻7章 大数の法則と中心極限定理](../原稿/6巻/07_大数の法則と中心極限定理.md) | [ProbabilityLimitLaws.lean](ProbabilityLimitLaws.lean) | 標本平均の期待値と分散、チェビシェフの不等式による定理7.1 の弱法則、概収束による強法則。定理7.2 の標準化した和の分布収束と、原稿どおり標本平均の区間確率で書いた正規積分への収束 |
| [6巻8章 統計](../原稿/6巻/08_統計.md) | [DescriptiveStatistics.lean](DescriptiveStatistics.lean) | 有限データで平均が二乗誤差を一意に最小化すること。説明変数にばらつきがあるときの最小二乗直線と解の一意性、両変数の標準偏差が正のときの相関係数による傾きの表示 |
| [6巻9章 推定と検定](../原稿/6巻/09_推定と検定.md) | [StatisticalInference.lean](StatisticalInference.lean) · [ProbabilityLimitLaws.lean](ProbabilityLimitLaws.lean) | 標本平均と不偏分散（分母 $n-1$）の不偏性、標本平均の分散。100回のうち60回表が出た例の正確な両側 p 値が0.056と0.057の間にあること |
| [6巻10章 場合の数と確率の武器庫](../原稿/6巻/10_場合の数と確率の武器庫.md) | [CountingTechniques.lean](CountingTechniques.lean) | 重複組合せ、カタラン数による道の数、定理10.1 のバーンサイドの補題、指示変数の和の期待値 |
| [7巻1章 ベクトル空間](../原稿/7巻/01_ベクトル空間.md) | [LinearAlgebraCore.lean](LinearAlgebraCore.lean) | 部分空間の和と共通部分、有限個のベクトルが生成する部分空間と線形結合の同値 |
| [7巻2章 一次独立と基底と次元](../原稿/7巻/02_一次独立と基底と次元.md) | [LinearAlgebraCore.lean](LinearAlgebraCore.lean) | 定理2.1〜2.3 の有限次元での基底の存在、次元による基底の判定、部分空間の次元と座標表示の一意性 |
| [7巻3章 線形写像と行列](../原稿/7巻/03_線形写像と行列.md) | [LinearAlgebraCore.lean](LinearAlgebraCore.lean) | 基底で指定した値からの線形写像の構成と一意性、表現行列と合成、核による単射の判定と次元定理 |
| [7巻4章 連立一次方程式と掃き出し法](../原稿/7巻/04_連立一次方程式と掃き出し法.md) | [MatrixEquations.lean](MatrixEquations.lean) | 可逆な行変換を両辺に施したとき、連立方程式の解が保存されること。本文の3元の方程式が $(2,0,2)$ を唯一の有理解にもつこと |
| [7巻5章 行列式](../原稿/7巻/05_行列式.md) | [MatrixEquations.lean](MatrixEquations.lean) | 行列式の積と転置、一行の線形性と他の行の定数倍を加える操作、行列式による可逆性と解の一意性の判定、余因子行列とクラメルの公式 |
| [7巻6章 固有値と固有ベクトル](../原稿/7巻/06_固有値と固有ベクトル.md) | [MatrixEquations.lean](MatrixEquations.lean) | 特性多項式による固有値の判定、定理6.1 と系6.2 の固有ベクトルの独立性と基底、定理6.3 のトレースと固有値、定理6.4 のケーリー・ハミルトン |
| [7巻7章 内積空間と直交性](../原稿/7巻/07_内積空間と直交性.md) | [OrthogonalGeometry.lean](OrthogonalGeometry.lean) | コーシー・シュワルツの不等式、非零ベクトルでの等号条件、ノルムの三角不等式と三平方の定理。グラム・シュミット法が張る部分空間の保存と正規直交基底、直交射影の公式と距離の最小性 |
| [7巻8章 スペクトル定理](../原稿/7巻/08_スペクトル定理.md) | [OrthogonalGeometry.lean](OrthogonalGeometry.lean) | 実有限次元内積空間の対称な写像の正規直交固有基底、実対称行列の直交対角化。二次曲線の判別式が二次形式の行列式の $-4$ 倍であること |
| [7巻9章 フーリエ級数](../原稿/7巻/09_フーリエ級数.md) | [FourierSeries.lean](FourierSeries.lean) | 定理9.1 の正弦・余弦の内積、複素フーリエ級数の二乗平均収束、複素係数によるパーセヴァルの等式。一次ベルヌーイ多項式で表したのこぎり波にパーセヴァルを適用してバーゼル問題を解く |
| [7巻10章 ベクトル解析](../原稿/7巻/10_ベクトル解析.md) | [VectorCalculus.lean](VectorCalculus.lean) | 方向微分の内積表示と非零の勾配が最急上昇方向を与えること、混合偏微分の対称性から `rot grad = 0` と `div rot = 0` |
| [7巻11章 積分定理](../原稿/7巻/11_積分定理.md) | [VectorCalculus.lean](VectorCalculus.lean) · [SurfaceStokes.lean](SurfaceStokes.lean) | 定理11.1 の線積分の基本定理、定理11.2 の直方体でのガウスの発散定理、定理11.3 の長方形でのグリーンの定理、定理11.4 の長方形からパラメータ表示した曲面でのストークスの定理 |
| [8巻1章 群](../原稿/8巻/01_群.md) | [GroupTheoryCore.lean](GroupTheoryCore.lean) | 単位元・逆元の一意性と消去法則、三点の置換で積が可換でない例 |
| [8巻2章 部分群と準同型](../原稿/8巻/02_部分群と準同型.md) | [GroupTheoryCore.lean](GroupTheoryCore.lean) | 補題2.1 と定理2.2 の剰余類とラグランジュ、系2.3・2.4 の元の位数・素数位数の群、定理2.5・2.6 の剰余群と第一同型定理 |
| [8巻3章 いろいろな群](../原稿/8巻/03_いろいろな群.md) | [GroupTheoryCore.lean](GroupTheoryCore.lean) · [SlidingParity.lean](SlidingParity.lean) | 定理3.1〜3.4 の巡回群の分類、置換の巡回分解と一意性、互換の個数からの符号、交代群の単純性。ケイリーの定理、二面体群の位数・生成元の関係式・非可換性。15パズルで空欄を固定した二枚の交換が不可能なこと |
| [8巻4章 環](../原稿/8巻/04_環.md) | [FieldExtensions.lean](FieldExtensions.lean) · [JacobianCounterexample.lean](JacobianCounterexample.lean) | 剰余環の積、環の第一同型定理、素イデアルによる剰余が整域になること。§4.5 の複素三変数多項式写像の形式偏微分から行列式 $-2$ を導き、異なる三点の像が一致することを確認 |
| [8巻5章 体](../原稿/8巻/05_体.md) | [FieldExtensions.lean](FieldExtensions.lean) | 極大イデアルで割った剰余環の体構造、有限体の位数、素数べきごとの存在と同型を除く一意性、有限体の乗法群の巡回性 |
| [8巻6章 体の拡大](../原稿/8巻/06_体の拡大.md) | [FieldExtensions.lean](FieldExtensions.lean) · [GeometricConstructions.lean](GeometricConstructions.lean) | 最小多項式と既約性、単拡大のべき基底と多項式の剰余体による表示、拡大次数の乗法性、平方根の添加と作図の次数条件 |
| [8巻7章 ガロア理論](../原稿/8巻/07_ガロア理論.md) | [FieldExtensions.lean](FieldExtensions.lean) · [RadicalObstructions.lean](RadicalObstructions.lean) | 有限ガロア拡大の次数と群の位数、中間体と部分群の反順序同型、既約多項式のガロア群が非可解なら根をべき根で表せないこと。`X ^ 5 - 4 * X + 2` の根をべき根で表せないことと、5以上の各次数での反例の存在 |
| [8巻8章 圏論](../原稿/8巻/08_圏論への扉.md) | [CategoricalStructures.lean](CategoricalStructures.lean) | 集合でのモノ射・エピ射と単射・全射、直積と商の普遍性、点付き自己写像の圏での自然数の始対象性、二重双対への評価写像の自然性 |
| [9巻1章 数を機械で表す](../原稿/9巻/01_数を機械で表す.md) | [DiscreteComputing.lean](DiscreteComputing.lean) | 固定幅の符号なし整数の剰余演算、二の補数による符号反転と符号付き整数の範囲。8ビットの最小値を反転してもビット列が同じになる例 |
| [9巻2章 ブール代数と論理回路](../原稿/9巻/02_ブール代数と論理回路.md) | [BooleanCircuits.lean](BooleanCircuits.lean) | 入力が1本以上あれば、有限真理値表から選言標準形の回路を作れることと、その回路を NAND だけで評価の結果を保って書き換えられること |
| [9巻3章 離散数学](../原稿/9巻/03_離散数学.md) | [DiscreteComputing.lean](DiscreteComputing.lean) | 握手補題、奇数次数の頂点数の偶性、木の特徴づけ、オイラー路が存在するときの頂点の次数の必要条件 |
| [9巻4章 アルゴリズムと計算量](../原稿/9巻/04_アルゴリズムと計算量.md) | [AlgorithmComplexity.lean](AlgorithmComplexity.lean) | 定理4.1 の二分岐決定木の比較回数の下界、マージソートの出力が整列した順列になること、入力サイズが2のべきの場合の併合コストの漸化式 |
| [9巻5章 計算できないこと](../原稿/9巻/05_計算できないこと.md) | [DiscreteComputing.lean](DiscreteComputing.lean) | 部分再帰関数のコードについて、固定した入力での停止が決定不能かつ半決定可能であり、非停止は半決定できないこと |
| [9巻6章 P と NP](../原稿/9巻/06_PとNP.md) | [TwoSat.lean](TwoSat.lean) | §6.6 の 2-SAT の判定条件。含意グラフのどの強連結成分も変数とその否定を同時に含まないことと、充足する割当てが存在することの同値 |
| [9巻7章 浮動小数点の罠](../原稿/9巻/07_浮動小数点の罠.md) | [FloatingPointRounding.lean](FloatingPointRounding.lean) | 中間を偶数側に取る最近接丸めと間隔の半分の絶対誤差上界。倍精度の該当する間隔で計算した 0.1 + 0.2 の不一致と足し算の非結合性 |
| [9巻8章 暗号と数論](../原稿/9巻/08_暗号と数論.md) | [RsaArithmetic.lean](RsaArithmetic.lean) | 定理8.1 の RSA の合同式。メッセージが素因数の倍数である場合を含め、二つの素数を法とする結果を中国剰余定理で結ぶ |
| [9巻9章 乱数と乱択アルゴリズム](../原稿/9巻/09_乱数と乱択アルゴリズム.md) | [RandomizedMethods.lean](RandomizedMethods.lean) · [ProbabilityLimitLaws.lean](ProbabilityLimitLaws.lean) | 線形合同法の列がやがて周期的になり、周期が法以下になること。独立同分布・有限分散の標本平均の分散と誤差確率の上界。3-SAT のランダムウォークの解析は対象外 |
| [9巻10章 結び](../原稿/9巻/10_結び.md) | [NaturalNumbers.lean](NaturalNumbers.lean) · [DecimalCompleteness.lean](DecimalCompleteness.lean) · [Euler.lean](Euler.lean) · [DiscreteComputing.lean](DiscreteComputing.lean) | 振り返りに登場する自然数の加法、小数の完備性、オイラーの等式、停止性問題の決定不能性 |
| [EX巻1章 問題を分解する](../原稿/EX/01_問題を分解する.md) | [NaturalNumbers.lean](NaturalNumbers.lean) · [ArcComparison.lean](ArcComparison.lean) · [Euler.lean](Euler.lean) | 再帰定義からの 1 + 1 = 2、弧長による π と複素指数級数からのオイラーの等式 |
| [EX巻2章 具体例で手を動かす](../原稿/EX/02_具体例で手を動かす.md) | [ProofExamples.lean](ProofExamples.lean) · [IntegralCalculus.lean](IntegralCalculus.lean) | 30031 の素因数、素数を与える二次式の40例と反例、フェルマー数の反例、二乗の積分 |
| [EX巻3章 既知の問題に帰着する](../原稿/EX/03_既知の問題に帰着する.md) | [Sequences.lean](Sequences.lean) · [PolynomialEquations.lean](PolynomialEquations.lean) · [ProofExamples.lean](ProofExamples.lean) | 漸化式の固定点と特性方程式、多項式の除法、多項式を変数で掛ける写像が単射であり全射でないこと |
| [EX巻4章 逆から考える](../原稿/EX/04_逆から考える.md) | [Logic.lean](Logic.lean) · [Irrationality.lean](Irrationality.lean) · [NaturalNumbers.lean](NaturalNumbers.lean) | 対偶・背理法、平方根の無理性、自然数の帰納法 |
| [EX巻5章 行き詰まったときの戦略](../原稿/EX/05_行き詰まったときの戦略.md) | [TwoSat.lean](TwoSat.lean) · [CoordinateGeometry.lean](CoordinateGeometry.lean) · [OrthogonalGeometry.lean](OrthogonalGeometry.lean) | 例に挙がる論理式の含意グラフへの変換、幾何の座標表示、内積空間の三平方 |
| [EX巻6章 難問との付き合い方](../原稿/EX/06_難問との付き合い方.md) | [FermatExponents.lean](FermatExponents.lean) · [DiscreteComputing.lean](DiscreteComputing.lean) | フェルマーの最終定理の指数3・4の場合、停止性問題の決定不能性 |
| [EX巻7章 武器庫という思想](../原稿/EX/07_武器庫という思想.md) | [IntegerTechniques.lean](IntegerTechniques.lean) · [IntegrationTechniques.lean](IntegrationTechniques.lean) · [CountingTechniques.lean](CountingTechniques.lean) | 整数論、積分、数え上げで再利用する補題の例 |
| [EX巻8章 不可能性の証明](../原稿/EX/08_不可能性の証明.md) | [Irrationality.lean](Irrationality.lean) · [ComplexPairs.lean](ComplexPairs.lean) · [FermatExponents.lean](FermatExponents.lean) · [ConstructiblePoints.lean](ConstructiblePoints.lean) · [Transcendence.lean](Transcendence.lean) · [RadicalObstructions.lean](RadicalObstructions.lean) · [DiscreteComputing.lean](DiscreteComputing.lean) · [AlgorithmComplexity.lean](AlgorithmComplexity.lean) · [ProofExamples.lean](ProofExamples.lean) | 平方根の無理性、複素数の順序、フェルマーの指数3・4、立方体倍積・60度の三等分・円の正方化の作図不能性、一般五次方程式の根号解法の反例、停止性、比較ソートの下界、実数の非可算性 |

0巻4章の自然数は Lean の帰納型で構成します。同型の証明は、二つの任意の体系に帰納法と原始再帰による写像の存在を仮定し、0 と後者を保つ互いに逆な写像を構成します。

小数の筆算は Lean 標準の自然数と商・余りで表し、定理7.5 は二つの筆算の整数部とすべての小数桁が一致するとき、たすき掛けの積が一致することを示します。§7.13 の逆向きは、繰り返しに 9 以外の数字を含むとき、原稿の分数を筆算して繰り返しの前と最初の一周期が指定の値を持つこと、以降の数字が周期的に繰り返すことを示します。途中から 9 だけが続く列を筆算が生成できないことも、§7.17 に対応させて検証しています。

定理9.5 では、桁数ごとに取りうる有限な接頭辞の最大値を選びます。最大値の列が一つの小数を定めることを自然数の商と余りで示し、末尾がすべて9になった場合は繰り上がりを検証します。集合の元がすべて負なら、絶対値の小数の接頭辞の最小値から下限を作ります。この上限構成は実数の定義に依存しません。構成定理9.A では、小数の下からの近似を足し合わせた上限を和とし、絶対値の切り捨ての積を取ってから符号を付けます。逆数の絶対値は上からの近似の逆数の上限です。有理数の埋め込みと四則が mathlib の実数の演算と一致することを証明し、この対応を使って体の法則と順序との両立を確認しています。形式化では mathlib の体と同じく `0⁻¹ = 0` と定めています。原稿で扱う逆数と除算の対象は、零以外の逆数と零以外で割る場合です。

定理3.11 の稠密性の議論は、有理数比での比例、射影が順序を保つこと、比を挟む点の稠密性を仮定します。座標模型の比例定理は二直線の方向から、二角による相似は内角和と正弦定理から証明します。メネラウスとチェバは行列式で検証し、チェバの逆では三つの半平面の内部にある共通点を座標で構成します。定理6.1 の相似の証明は、二角相等から辺の比が出ることと、斜辺の内部に垂線の足を取れることを仮定します。面積の証明は、分割した領域の面積の等式を仮定します。座標模型では内積と逆余弦で角を定義し、公理4 の角度を指定した半直線を同距離の点として構成します。角の二等分線定理には行列式による正弦の表示を使います。錯角の位置を行列式の符号で指定し、二直線の方向と交点を計算しています。三角形の内角和と対辺上の点での角の加法には mathlib のユークリッド角を使います。原稿の定理2.2 は外角の不等式を平行線の導入に使います。座標模型では内角和を使って外角の不等式を得ています。2巻の公理から垂線や相似を導く原稿の証明には未形式化の段階があります。

円周角と外接円の直径の関係は、円の方程式と行列式から得ています。この関係を使い、円周角が中心角の半分になる場合とその補角になる場合を弦に対する位置で判定しています。逆は、二点が弦の直線の同じ側にあることを行列式の符号で表して証明しています。

作図の模型は有限個の有理座標の点から始め、その時点で使える点から直線と円を定め、交点を一つずつ加えます。直線と円の交点は、直線に沿った成分を得るために平方根を一度添加します。中心の異なる二円には二式の差から直線を得る同じ手法を使います。逆向きには、円で距離を写し、直線の交点で積と逆数を作り、半円と垂線の交点で平方根を作ります。

正多角形の単位円上の頂点が作図できるなら、頂点数のオイラーのトーシェントが2の冪を割り切り、頂点数は2の冪と相異なるフェルマー素数の積になります。逆向きには、円分体のガロア群に部分群の列を取り、固定体の列で二次拡大を一段ずつ進めます。これにより頂点の両座標を平方根で表し、交点操作で全頂点を一つの手順にまとめます。正十七角形はこの十分性から、正七・九・十一角形の作図不能性はトーシェントの条件から従います。

ポアンカレ円板では、原点と同一直線上に並ばない二点について境界と直交する円の中心を二元一次方程式から一意に求めます。原点と同一直線上に並ぶ異なる二点には、そのような円はありません。線素の保存は円板内の点を原点へ移すメビウス変換で確認しています。双曲幾何の公理系全体、ジラールの面積公式、ガウス・ボネの定理は未形式化です。

長方形の面積には、非負性と辺に平行な切断での加法性、単位正方形の面積が1であることを仮定します。有理数の辺で求めた値から実数の辺の場合を挟みます。三角形の面積は行列式の絶対値の半分で表し、垂線の足からの距離を高さとして計算します。

2巻5章と5巻11章の角柱では定数関数 `B`、角錐では頂点からの距離 `x` に対して `B(x/h)²` を高さ方向に積分します。円と球でも切り口の式から始めます。図形からその式を導く段階と、積分値が図形の面積や体積に一致することの証明は、この検証の範囲外です。

多項式の除法の一意性は、二つの余りの差の次数を除数の次数と比べて示します。有理根定理では標準の既約分数との対応を使います。アイゼンシュタインの判定では係数の最大公約数をくくり出した後に mathlib の判定とガウスの補題を使います。対称式の基本定理と代数学の基本定理も mathlib の結果を使います。カルダノの形式化では、補助二次方程式の平方根を与えたとき、三次方程式の解と条件を満たす二つの三乗根の和が同値であることを示します。

数列と関数の極限は原稿の ε-N・ε-δ による定義と mathlib の極限表示との同値を示しています。単調増加列の極限と縮小区間の共通点は上限から構成し、中間値の定理は原稿どおり二分した区間の列から証明します。極限の演算、収束部分列、コーシー列の完備性、最大値・最小値には mathlib の結果を使います。

級数の収束は、項を自然数の順に足した部分和の極限で定義します。絶対収束する場合に mathlib の `HasSum` と結び付けています。条件収束する場合は部分和と目標値を比べ、非負または負の未使用の項から添字が最小のものを取ります。添字が自然数の置換をなすこと、目標値が一定ならその値に収束すること、目標値を使用済みの負の項の個数にすると正の無限大へ発散することを示します。バーゼル問題では複素数の累乗の虚部を漸化式で多項式にし、根の和を求めてから弧長の不等式ではさみます。

複利の単調性はベルヌーイの不等式から、極限は原稿と同じく対数の 1 での微分から得ています。階乗級数の収束と誤差の評価には mathlib の結果を使い、誤差に階乗を掛けて 0 と 1 の間の整数が存在するという矛盾を導いています。`e` と `π` の超越性には mathlib のリンデマン・ワイエルシュトラスの定理を使います。単位円と同じ面積の正方形を作図できると、辺の長さの二乗 `π` が有限次拡大に入って代数的になるため矛盾します。

積分は mathlib の区間積分を使います。一般のダルブーの判定には、任意の分割の下和が任意の分割の上和以下であることと、共通の細分で下和を増やし上和を減らせることを仮定します。連続関数については、リーマン和の誤差を一様連続性から評価し、各小区間の極値を標本点に選んで下和と上和の極限を求めています。円の面積には原稿の三角置換を使い、球の断面積を表す積分は多項式の原始関数で計算します。

確率は、重みが非負で総和が1になる有限標本空間で、事象の重みの総和として定義します。誕生日の例では、全員の誕生日が異なる場合を単射の個数として数えています。チェビシェフの不等式は任意の正の閾値で証明し、分散が正の場合に標準偏差の倍数に適用します。相関係数の等号条件では、重みが正のすべての点で二つの変数が一次式で結ばれることを示します。

6巻5章と7章では、mathlib の確率測度を使います。幾何分布の Lean 側の添字は成功の前に起きた失敗の回数で、原稿の試行回数より1少なくなります。弱法則は標本平均の分散をチェビシェフの不等式に代入します。強法則と中心極限定理は mathlib の結果を使い、中心極限定理では、正規分布が区間の両端に確率を割り当てないことから区間確率の極限を取り、正規密度の積分に置き換えます。

平方根、指数・正弦・余弦の級数の収束と円周率での三角関数値は mathlib の結果を使っています。弧長で定義した正弦は、二分法による中間値の定理で存在を示し、座標の変化量から内接折れ線を評価して極限を得ました。mathlib の値との一致には、正弦の級数から得た近似の誤差評価を使います。この一致を通じて弧長で得た極限を正弦・余弦の微分に使っています。四分円内での弧長と接線の比較は弦を接線に平行な二つの成分に分けて示し、上半円の任意の四分円以下の部分弧への拡張には mathlib との一致を使います。凸多角形の周長単調性を使う原稿の証明は未形式化です。

表に示した範囲以外の原稿は未検証です。たとえばコーシーの積分公式は円上で検証しており、一般の閉曲線での積分公式と留数定理は未形式化です。ストークスの定理は長方形からパラメータ表示した曲面で検証しており、複数の曲面片を貼り合わせる議論が残ります。ほかに、同体積の立方体と正四面体に対するデーンの不変量、Student の t 分布を使う推測、15パズルの偶奇条件の十分性、クック・レヴィンの定理が未形式化です。

1巻13章の一般のフェルマーの最終定理には、Lean 4.33.1 による外部の公開証明があります。[公開リポジトリの検証結果](https://github.com/anthropics/fermats-last-theorem#how-it-was-verified) と [公理を確認する Lean ファイル](https://github.com/anthropics/fermats-last-theorem/blob/main/FinalCheck.lean) を参照できます。このリポジトリのビルドで検証した範囲は、表の指数3・4と奇素数への還元です。
