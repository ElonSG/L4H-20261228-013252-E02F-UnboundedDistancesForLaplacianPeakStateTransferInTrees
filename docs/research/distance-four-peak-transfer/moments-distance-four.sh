#!/bin/sh
set -eu

limit=5040
printf 'order poles path-degree-sum path-square-sum feasible-degree-multisets\n'
a=2
while [ "$((a * (a + 1) * (a + 2) * (a + 3) * (a + 4)))" -lt "$limit" ]; do
  b=$((a + 1))
  while [ "$((a * b * (b + 1) * (b + 2) * (b + 3)))" -lt "$limit" ]; do
    c=$((b + 1))
    while [ "$((a * b * c * (c + 1) * (c + 2)))" -lt "$limit" ]; do
      d=$((c + 1))
      while [ "$((a * b * c * d * (d + 1)))" -lt "$limit" ]; do
        e=$((d + 1))
        while [ "$((a * b * c * d * e))" -lt "$limit" ]; do
          if [ "$((a % 2 + c % 2 + e % 2))" -eq 0 ] && [ "$((b % 2 + d % 2))" -eq 2 ]; then
            order=$((a * b * c * d * e))
            sum=$((a + b + c + d + e - 1))
            sq=$((a * a + b * b + c * c + d * d + e * e - 1 - 2 * (sum - 4)))
            cube=$((a * a * a + b * b * b + c * c * c + d * d * d + e * e * e - 1))
            count=0
            i=1
            while [ "$((5 * i))" -le "$sum" ]; do
              j="$i"
              while [ "$((i + 4 * j))" -le "$sum" ]; do
                k="$j"
                if [ "$k" -lt 2 ]; then k=2; fi
                while [ "$((i + j + 3 * k))" -le "$sum" ]; do
                  l="$k"
                  while [ "$((i + j + k + 2 * l))" -le "$sum" ]; do
                    m=$((sum - i - j - k - l))
                    if [ "$m" -lt "$e" ] && [ "$((i * i + j * j + k * k + l * l + m * m))" -eq "$sq" ]; then
                      delta=$((cube - i * i * i - j * j * j - k * k * k - l * l * l - m * m * m))
                      if [ "$((delta % 3))" -eq 0 ]; then
                        neighbor_sum=$((delta / 3 - sq))
                        if [ "$neighbor_sum" -ge "$((sum - 8))" ] &&
                          [ "$neighbor_sum" -le "$((order - 5))" ] &&
                          [ "$neighbor_sum" -le "$(((sum - 8) * (e - 1)))" ]; then
                          count=$((count + 1))
                        fi
                      fi
                    fi
                    l=$((l + 1))
                  done
                  k=$((k + 1))
                done
                j=$((j + 1))
              done
              i=$((i + 1))
            done
            printf '%s %s,%s,%s,%s,%s %s %s %s\n' "$order" "$a" "$b" "$c" "$d" "$e" "$sum" "$sq" "$count"
          fi
          e=$((e + 1))
        done
        d=$((d + 1))
      done
      c=$((c + 1))
    done
    b=$((b + 1))
  done
  a=$((a + 1))
done
