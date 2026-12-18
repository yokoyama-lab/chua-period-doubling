set terminal pngcairo size 1060,660 enhanced font "DejaVu Sans,30"
set output "separation.png"
set datafile separator comma
set logscale x
set format x "10^{%L}"
set xrange [0.00001:0.026]
set yrange [0.02722:0.02799]
set xtics out nomirror
set ytics 0.0002 out nomirror format "%.4f"
set lmargin 12
set rmargin 2
set tmargin 2
set bmargin 4.5
set xlabel "Gain offset {/Symbol m}" offset 0,0.15
set ylabel "Scaled separation" offset 1,0
set key off
plot "supplement/separation.csv" using 1:3 with points pointtype 7 pointsize 1.5 linecolor rgb "#1f425c", \
     0.027889851577 with lines linewidth 2 dashtype 2 linecolor rgb "#a23924"
