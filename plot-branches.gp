set terminal pdfcairo enhanced size 3.28in,1.88in font "DejaVu Sans,8"
set output "branches.pdf"
set datafile separator comma
set multiplot
set key off
set border 3 linewidth 0.65
set xtics out nomirror scale 0.42
set ytics out nomirror scale 0.42
set yrange [0.7998:0.8031]
set ytics 0.001 format "%.3f"
set tmargin at screen 0.89
set bmargin at screen 0.24
set lmargin at screen 0.165
set rmargin at screen 0.535
set xrange [14.987:15.307]
set xtics 15,0.1,15.3 format "%.1f"
set xlabel "Gain {/Symbol l}" offset 0,0.5
set label 1 "{/Times-Italic x}" at graph -0.22,1.035 font ",10"
set label 2 "(a)" at graph 0.09,0.89
D = "supplement/branches.csv"
s = 15.282030849094895
x0 = 0.8011325249346389
set arrow 1 from s,graph 0 to s,graph 1 nohead dt 3 lw 0.7 lc rgb "#888888" back
set style line 1 lt 1 lw 1.6 lc rgb "#113d57"
set style line 2 lt 1 lw 1.6 lc rgb "#ab3a15"
set style line 3 lt 1 lw 1.25 dt (3,2) lc rgb "#111111"
set object 1 circle at 15,0.8005956007182327 size screen 0.010 fillcolor rgb "#113d57" fillstyle solid front
set object 2 circle at s,x0 size screen 0.010 fillcolor rgb "white" fillstyle solid border lc rgb "black" front
plot D i 0 using 1:2 w l ls 1, D i 1 using 1:2 w l ls 3, D i 2 using 1:2 w l ls 2, D i 2 using 1:3 w l ls 2
unset object 1
unset label 1
unset ytics
set lmargin at screen 0.62
set rmargin at screen 0.96
set xrange [15.274:15.301]
set xtics ("15.28" 15.28, "15.29" 15.29, "15.30" 15.30)
set label 2 "(b)" at graph 0.035,0.89
set label 3 "{/Symbol l}_*" at first s,graph 1.065 center
replot
unset multiplot
