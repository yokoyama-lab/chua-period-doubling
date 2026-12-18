# 安全制御された Chua 回路の超臨界周期倍化

[Overleaf で証明を読む](https://www.overleaf.com/project/6b042433eb092014e04eed65)（`chua-period-doubling.pdf`・7ページ・要閲覧権限） · [LaTeX 原稿](proof.tex) · [臨界点の証明書](supplement/flip_certificate.json) · [詳しい検算手順](supplement/README.md)

[潮俊光による電子情報通信学会技術研究報告 NLP2025-150](https://ken.ieice.org/ken/paper/202603191ctE/) の図6を出発点に、安全境界 $H_z=-3.17$ と $A_3=0$ を固定し、ゲイン $\lambda=A_1$ を15から15.3まで上げる。図6の周期軌道はどこで安定性を失い、その先にどんな振動が現れるかを調べた。

**臨界ゲインは $15.282030849094 \leq \lambda_\ast \leq 15.282030849095$ に入る。** この値を越えると元の周期軌道は不安定になり、安全集合内に局所吸引的な倍周期軌道が現れる。臨界点での元の最小周期は $10.820726159365 \leq T_\ast \leq 10.820726159366$ で、倍周期軌道の最小周期は臨界点に近づくと $2T_\ast$ に近づく。

![ゲインに対する断面の x 座標。左は全区間、右は分岐点付近。](branches.png)

白丸が分岐点。青い実線は安定な元の軌道、破線は安定性を失った元の軌道。**赤い上下の線は、一つの軌道が交互に通る二点**を表す。線の位置は数値近似で描いた。定理1の一意性は追跡した枝上で乗数が −1 になるゲインについて述べている。任意の初期状態からの収束は主張しない。

## 証明の読み方

1. **局所帰還写像を作る**（第4節）。切替を含む一周を11区間に分け、切替面を横切ることと、局所断面に初めて戻ることを確かめる。
2. **分岐点を囲い込む**（第5節）。周期軌道の方程式と帰還写像の乗数が −1 になる条件を同時に解く。乗数のゲイン微分と二回帰還の三次係数の符号から、安定な倍周期軌道がゲインの大きい側に生じると判定する。[検算コード](supplement/certify_flip.py) と [三次係数の別計算](supplement/check_second_return.py) を収録した。
3. **図6とつなぐ**（第3・5・6節）。[元の枝の193区間](supplement/primary_full_certificate.json) と [倍周期枝の接続部分の192区間](supplement/doubled_bridge_certificate.json) を追跡する。ゲイン15で図6の初期状態が吸引域に入ることは [293回のイベントの記録](supplement/figure6_basin_replay.json) で扱う。

## 手元での検算

リポジトリ直下で Python 3.10 以降の標準ライブラリだけを使って実行できる。

```sh
python3 -B -S supplement/check_links.py
python3 -B -S supplement/audit_certificates.py \
  --case flip --case second_return --case periodic --case representative_gains --timeout 90
```

最初のコマンドは保存記録の整合性を調べる。次のコマンドは臨界点、二回帰還、図6の周期軌道、代表ゲインの4件を一時ディレクトリで再計算し、保存済みの証明書と照合する。成功時の JSON は `"totals": {"verified": 4}` を含む。制限時間は各項目に適用される。

### 検証の範囲と来歴

- 査読前の計算機援用証明。Lean 4 の形式化は安全性、区間演算、射撃法の一部などを対象とする。定理全体の判定には本文の数学的議論と Python による区間検算を使う。
- 初版では上の4件を再計算し、全区間については保存記録の整合性を確認した。全区間の区間演算と Lean のビルドは今回再実行していない。全区間の再生手順は [検算ファイルの説明](supplement/README.md) にある。
- [以前の全域検算記録](supplement/VERIFICATION.md) にある `continuation.py` の SHA-256 は `b3f9aa09338fb71f834a5769031c639076032cefde54c8d9ea1971f71bea02bc`。初版に収録した [同名のファイル](supplement/continuation.py) は `b229da702be4ecfee75f204df90c699b5c934b59267c78bb13937749624f26b4`。両版の同等性は未確認。臨界点と三次係数の検算はこの継続検証器に依存しない。
- 原稿は元の研究用原稿の第1〜6節と参考文献を独立して組版したもの。ソースの根拠コメント中の `96dd1c1` は移管元のコミットを指す。`figure6_basin_certificate.json` のコマンド記録に含まれる出力先はファイル名だけにした。

## PDF の再作成

PDF は Overleaf に保管する。ここから再作成する場合は、収録済みの数値データと gnuplot（pdfcairo）、upLaTeX、dvipdfmx を使う。

```sh
mkdir -p build
gnuplot plot-branches.gp
uplatex -interaction=nonstopmode -halt-on-error -output-directory=build proof.tex
uplatex -interaction=nonstopmode -halt-on-error -output-directory=build proof.tex
dvipdfmx -q -o build/chua-period-doubling.pdf build/proof.dvi
```
