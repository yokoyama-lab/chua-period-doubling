# 検算ファイル

以下の区間検算は Python 3.10 以降の標準ライブラリだけで動く。
コマンドはこのディレクトリで実行する。全項目の実行結果をまとめてJSONに出すには、
次のコマンドを使う。

    python3 -B -S audit_certificates.py --timeout 60

各検算は隔離コピー内で実行する。保存済み証明書と一致した検算は verified となる。
時間切れ、検算条件の不成立、出力の不一致は別の状態として記録し、
検算の不成立だけから反例の存在は結論しない。--case で項目を指定できる。

| 対象 | コマンド | 記録 |
| --- | --- | --- |
| 図6の境界での全6アフィン領域の平衡点と線形安定性 | python3 -B -S certify_equilibria.py | equilibrium_certificate.json |
| 図6の周期軌道 | python3 -B -S certify_orbit.py | periodic_certificate.json |
| 図6の周期軌道の断面吸引域に含まれる正方形 | python3 -B -S certify_figure6_trap.py | figure6_trap_certificate.json |
| 超臨界周期倍化 | python3 -B -S certify_flip.py | flip_certificate.json |
| 元の周期軌道が吸引的なゲイン区間 | python3 -B -S certify_primary_stability.py | primary_stability_certificate.json |
| 倍周期枝の有限ゲイン幅と安定性 | python3 -B -S certify_doubled_branch.py | doubled_certificate.json |
| 臨界点側の倍周期枝の拡張 | python3 -B -S certify_doubled_extension.py critical | doubled_extension_critical.json |
| 15.3の周りの倍周期枝 | python3 -B -S certify_doubled_extension.py upper | doubled_extension_upper.json |
| 三次係数の照合と断面上の分離の漸近係数 | python3 -B -S check_second_return.py | second_return_certificate.json |
| 安全境界に対する臨界ゲインの点感度 | python3 -B -S certify_boundary_sensitivity.py | boundary_sensitivity_certificate.json |
| 超臨界性が保たれる安全境界の範囲 | python3 -B -S certify_boundary_interval.py | boundary_interval_certificate.json |
| 安全境界の範囲全域で局所吸引性が保たれる固定ゲイン3点 | python3 -B -S certify_robust_gain.py | robust_gain_certificate.json |
| 境界とゲインの同時変動に対する3矩形での局所吸引性 | python3 -B -S certify_robust_gain.py --gain-width-bits 30 | robust_gain_rectangle_n30.json |
| 図6と臨界点の周りの局所枝 | python3 -B -S certify_primary_branch.py | primary_branch_certificate.json |
| 図6と15.3の倍周期軌道の作動時間比と最小安全余裕 | python3 -B -S certify_orbit_observables.py | orbit_observables_certificate.json |
| 代表ゲインの3軌道 | python3 -B -S gain_pilot.py | gain_pilot.json |

四次テイラー区間で拡大した局所枝は、保存済みの小区間データ3本を
それぞれ次のように検算する。各ファイルは独立したゲイン区間を覆う。

    python3 -B -S continuation.py verify --partial continuation/figure6.json
    python3 -B -S continuation.py verify --partial continuation/critical.json
    python3 -B -S continuation.py verify --partial continuation/representative.json

継続の区分を追加するときは continuation.py の propose を使う。初期の共有節点は
continuation_joins.json に保存した。分割した入力をまとめて verify に渡すと、
ゲイン区間の連続性と共有節点の完全一致に加え、図6、臨界軌道、15.3 の
各軌道が認証済みの枝上にあるかを確認する。
prepare_primary_candidates.py は共有節点を持つ全域の数値候補を生成する。
分割実行した証明書の出力と候補ハッシュは assemble_primary.py で照合できる。
全域の確認には、各区間での実際の verify 実行が必要である。
保存済みの全域データを通しで再生するには、
計算枠を確保した環境で次を実行する。

    python3 -B -S continuation.py verify continuation/full/chunk-*.json

primary_full_certificate.json に、12分割実行から集約した全193小区間と
3基準軌道の確認結果、入力ごとのSHA-256を記録した。
一括検算器の既定対象は短い検算とする。

同じ主周期枝上で乗数の符号と周期の単調性を調べるには、各分割で次を実行する。

    python3 -B -S certify_primary_spectrum.py --first 600 --last 601 > spec-600.json
    python3 -B -S certify_primary_spectrum.py --quantity period --first 600 --last 601 > period-600.json

600から611までの出力を作成し、2種類の出力を別々に
assemble_primary_properties.py に渡す。全域を検証できた場合にだけ完走と判定する。
全域の集約結果は primary_spectrum_certificate.json と
primary_period_certificate.json に保存した。

倍周期枝の接続は振幅で等分し、区間ごとに独立して検算できる。
以下の例は、192区間の先頭12区間を検算する。

    python3 -B -S certify_doubled_bridge.py certify --slabs 192 --start 0 --stop 12 --seconds 720 > shard-000.ndjson
    python3 -B -S certify_doubled_bridge.py assemble shard-*.ndjson

集約時には区間の全域被覆、隣接区間の共通端点にある解の包囲、
および両端で既存の認証済みの枝との接続を確認する。
192区間の全域検算の集約結果は doubled_bridge_certificate.json に保存した。
指定区間の完走は終了値0、区間評価で判定できない場合は2、時間切れは124とする。
集約結果が一部にとどまる場合は終了値3を返す。

候補データは shooting_data.json、flip_data.json、doubled_data.json、
gain_data.json に入っている。gain_pilot.json の numerical_minus_one_gain は
候補生成時の浮動小数点での推定値であり、臨界値の包含には flip_certificate.json を用いる。doubled_data.json は、振幅二乗が零での89変数の
中心と逆行列候補を分母 2^192 の整数で表す。既定の検算は振幅二乗 2^-33 までを覆う。
数値再現と候補の生成には NumPy と SciPy を用いる。

図6の厳密な初期点から断面吸引域に入ることは、保存済みの293イベントで再生できる。
適応実行と固定候補の再生の結果は figure6_basin_certificate.json と
figure6_basin_replay.json に保存した。両者の時刻と二進有理数の到達端点は一致した。

    python3 -B -S certify_figure6_transient.py --events-file figure6_basin_events.json --bits 2048 --degree 242 --max-events 293 --physical-time 2000 --wall-seconds 780

候補を生成しながら吸引域への進入を検査するときは、NumPyとSciPyを
利用できる計算環境で次を実行する。

    python3 -B run_figure6_fleet.py --output figure6-result.json

進入の確認時は entered_trap を返し、途中までの検証や時間切れでは
その時点の端点と使用した候補列を記録する。

数値図を再作成するには次を実行する。

    python3 -B reproduce.py
    OPENBLAS_NUM_THREADS=1 python3 -B gain_pilot.py --propose

図は親ディレクトリで生成する。

    gnuplot plot-orbit.gp
    OPENBLAS_NUM_THREADS=1 python3 -B supplement/sample_separation.py > supplement/separation.csv
    gnuplot plot-separation.gp

separation.csv は倍周期枝を数値追跡した値であり、破線の漸近係数は
second_return_certificate.json の区間の中点を使用する。
Lean と Mathlib v4.31.0 を用いる。Mathlibが見える状態で
python3 -B -S audit_lean.py を実行すると、必要な依存を順にコンパイルする。
Equilibria.lean は任意の安全境界と正のゲインでの平衡点を分類する。
既存プロジェクトから利用するときは lake env で起動するか、
ビルド済みのMathlibのディレクトリを LEAN_PATH に指定する。
行列指数のモデルは、入力区間が真値を含み、スケーリングの停止条件を満たす場合に
真値を包含することを示す。個別のPython証明書は上記の別コマンドで再生する。
行列指数の24入力と図6の固定中心の射撃残差について、両実装の整数端点を照合できる。
--jacobian を付けると、図6の区間ヤコビ行列と前処理後の誤差行列、
および整数演算による包含条件を追加で検算する。
結果は lean_endpoint_replay.json に保存した。

    python3 -B -S compare_lean_endpoints.py --jacobian --timeout 60

### 境界変動下のゲイン帯

certify_gain_bands.py は、境界半幅 2^-27 とゲインの小区間の直積で
射撃方程式の包含、縮小、切替条件を検証する。
ゲインの四次補間に境界方向の一次予測を加え、射撃残差の二階剰余と
射撃ヤコビ行列の共通境界変数を区間で扱う。
主周期側ではJury条件を検証する。倍周期側では、終端と始点の変分を
逆符号でつなぐ射撃行列の可逆性、通常の射撃行列の可逆性、
および負の発散積分を検証する。安定性は基準境界で認証済みの倍周期軌道から継承する。

検算は保存した二進有理数の入力を使い、標準ライブラリだけで動く。
基準軌道につながる小規模な再生例は次の通りである。

    python3 -B -S certify_gain_bands.py verify gain_bands/primary-pilot.json --stop 4 > primary-pilot.report.json
    python3 -B -S certify_gain_bands.py assemble gain_bands/primary-pilot.json primary-pilot.report.json

倍周期側はファイル名の primary を doubled に置き換える。
assemble は共有端点で解の一致を確認し、基準軌道との接続を再生する。
anchored_partial_range は基準軌道につながった部分範囲を示す。
目標範囲全体を認証した場合は complete と終了値0を返す。

## 査読用の対応表（2026-12-18）

このディレクトリで `python3 -B -S check_links.py` を実行すると、保存した主枝12入力の
ハッシュと端点、乗数・周期の参照先、倍周期枝の両端、過渡の到達区間と吸引域、
境界変動の2矩形を照合する。これは記録の整合検査に限る。
次の表で「短」は上の audit_certificates.py に --case を渡す。「全」は別途再生する。

| 原稿の主張 | 検算 | 保存記録 |
|---|---|---|
| 第3節の図6の周期軌道と断面の縮小 | 短 periodic, figure6_trap | periodic_certificate.json, figure6_trap_certificate.json |
| 同じ初期値からの到達 | 全 certify_figure6_transient.py の上記293イベント | figure6_basin_replay.json |
| 第5節の臨界ゲイン、横断、三次係数と離隔 | 短 flip, second_return | flip_certificate.json, second_return_certificate.json |
| 倍周期枝の分岐端、両端の継続と間の接続 | 短 doubled, doubled_extension_critical, doubled_extension_upper と全192区間 | doubled_certificate.json, doubled_extension_*.json, doubled_bridge_certificate.json |
| 境界感度と同時変動 | 短 boundary_sensitivity, boundary_interval と上記の2組各4区間 | boundary_*certificate.json, gain_bands/*-pilot-certificate.json |
| 第6節の代表点、時間比、安全余裕 | 短 representative_gains, orbit_observables | gain_pilot.json, orbit_observables_certificate.json |
| 定理1の主周期枝、周期倍化の一意性、周期の単調性 | 全 continuation.py と certify_primary_spectrum.py の2モード | primary_full_certificate.json, primary_spectrum_certificate.json, primary_period_certificate.json |

倍周期枝の全域を再生する例を示す。計算資源のある環境で実行すること。
各分割は互いに独立で、失敗した区間を集約に含めない。時間切れは判定不能を表す。

    set -eu
    out=$(mktemp -d)
    for start in $(seq 0 12 180); do
        python3 -B -S certify_doubled_bridge.py certify --slabs 192 --start "$start" --stop "$((start+12))" --seconds 3300 > "$out/shard-$start.ndjson"
    done
    python3 -B -S certify_doubled_bridge.py assemble "$out"/shard-*.ndjson > "$out/bridge.json"
    python3 -B -S -c 'import json,sys; sys.exit(json.load(open(sys.argv[1])) != json.load(open("doubled_bridge_certificate.json")))' "$out/bridge.json"

成功時は bridge_certified、192/192、anchors_attached が真、最後の比較の終了値は0。
集約は同一性と被覆を確認する段階なので、第三者による検算では各分割の生成も行う。
境界変動の2矩形は広い探索範囲のうち原稿に記載した部分を認証したもので、
assemble は anchored_partial_range と終了値2を返す。出力中の anchor_connected_range を確認する。

分岐図はリポジトリ直下で次の2行を実行する。主周期枝の節点と、22区間の射撃方程式を
数値的に解いた倍周期枝の断面座標を用いる。描画には NumPy、SciPy、gnuplot が必要。

    OPENBLAS_NUM_THREADS=1 python3 -B supplement/sample_branches.py > supplement/branches.csv
    gnuplot plot-branches.gp
