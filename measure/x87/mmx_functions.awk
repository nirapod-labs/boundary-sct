# Functions of x86-64 assembly files that write an MMX register.
#
#   awk -f mmx_functions.awk FILE...
#
# A function starts at an export (a label that does not begin with a dot)
# or at a label that some call instruction of the same file names; any
# other label belongs to the function above it. A write is an AT&T
# instruction whose last operand is %mm0 to %mm7. Prints one line per
# function with a write: file, function and the registers it writes, in
# order of first write.

FNR == 1 {
	file = FILENAME
	split("", t)
	while ((getline line < file) > 0)
		if (line ~ /^[ \t]+call[q]?[ \t]/) { split(line, a, /[ \t]+/); t[a[3]] = 1 }
	close(file)
	f = ""
}

/^[^ \t].*:$/ {
	l = substr($0, 1, length($0) - 1)
	if ((l in t) || l !~ /^\./) f = l
}

/,[ \t]*%mm[0-7][ \t]*$/ {
	r = $NF
	if (!((file, f, r) in seen)) {
		seen[file, f, r] = 1
		w[file, f] = w[file, f] " " r
		if (!((file, f) in order)) { order[file, f] = ++n; key[n] = file SUBSEP f }
	}
}

END {
	for (i = 1; i <= n; i++) { split(key[i], k, SUBSEP); print k[1] ": " k[2] ":" w[key[i]] }
}
