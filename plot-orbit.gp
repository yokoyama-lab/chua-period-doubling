set terminal pngcairo size 1100,1000 enhanced font "DejaVu Sans,31"
set output "orbit-fig6.png"
set datafile separator comma
set multiplot layout 2,1 margins 0.17,0.96,0.10,0.96 spacing 0.14
set tics out nomirror scale 0.5
set border linewidth 1.3
set key off
set ylabel "z" offset 0.5,0
set yrange [-3.45:3.4]
set ytics -3, 1, 3
set xlabel "x"
set xrange [-3.0:3.4]
set xtics -3,1,3
plot "supplement/orbit.csv" using 2:4 with lines linewidth 2.4 linecolor rgb "#1f425c", \
     "" using 2:($5>0 ? $4 : 1/0) with lines linewidth 6 linecolor rgb "#a23924", \
     -3.17 with lines linewidth 1.8 dashtype 2 linecolor rgb "#444444"
set xlabel "t"
set xrange [0:11]
set xtics 0,2,10
plot "supplement/orbit.csv" using 1:4 with lines linewidth 2.4 linecolor rgb "#1f425c", \
     "" using 1:($5>0 ? $4 : 1/0) with lines linewidth 6 linecolor rgb "#a23924", \
     -3.17 with lines linewidth 1.8 dashtype 2 linecolor rgb "#444444"
unset multiplot
