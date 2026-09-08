# P1: saturazione quando i quattro hub puri sono chiusi sotto \(P\)

Data: 2026-09-08. Risultato condizionale ottenuto senza enumeratori,
solver o codice matematico. **Non è un'esclusione di P1 o di un intero
tipo di ciclo di \(P\).**

Usiamo la notazione della
[nota sul sottografo hub](LOGIC-T6-P1-HUB-2026-09-08.md).
Supponiamo che la permutazione \(P\) conservi l'insieme \(A\) dei quattro
hub puri. Conserva allora anche i tre hub \(T_a,T_b,T_c\), sui quali
è un ciclo di lunghezza 3.

Siano \(W\) i venti orbiti esterni, \(K=D[A,A]\), \(Z=D[A,W]\) e
\(T=D[W,W]\). Quest'ultimo simbolo denota qui una matrice, non uno
degli hub decorati.

## Una somma di quadrati forza due vicini puri per ogni esterno

La matrice \(K\) è simmetrica, ha diagonale nulla e somma di riga 3.
Non esistono collegamenti fra \(A\) e i tre hub decorati.
Le quattro etichette di \(A\) sono tutte \(\{h\}\).
Il blocco su \(A\) dell'identità
\[
D^2+D=12I+6J-M^{\mathsf T}M
\]
è pertanto
\[
ZZ^{\mathsf T}=12I_4+5J_4-K^2-K. \tag{1}
\]

Ogni riga di \(Z\) ha somma 10. Poiché \(K\mathbf1=3\mathbf1\),
la (1) implica
\[
\sum_{w\in W}(Z^{\mathsf T}\mathbf1)_w=40,\qquad
\sum_{w\in W}(Z^{\mathsf T}\mathbf1)_w^2=80.
\]
Quindi, esattamente,
\[
\sum_{w\in W}\bigl((Z^{\mathsf T}\mathbf1)_w-2\bigr)^2
=80-4\cdot40+4\cdot20=0.
\]
Ne segue
\[
\boxed{\ d_w(A)=2\quad\text{per ogni }w\in W.\ } \tag{2}
\]

Se \(m_w\) è la cardinalità dell'etichetta di \(w\), il flusso totale
verso i sette hub è \(6-m_w\). Pertanto
\[
d_w(\{T_a,T_b,T_c\})=4-m_w. \tag{3}
\]
In particolare tutti i quad sono nonadiacenti ai tre hub decorati.
La (2) vale per il numero di vicini nel grafo originale, non soltanto
come media sull'orbita.

## Trasferimento di autovettori verso la matrice esterna

Sia \(f\) un autovettore di \(K\), ortogonale a \(\mathbf1\), con
autovalore \(\theta\). Estendiamolo per zero sugli altri 23 orbiti.
Poiché è sostenuto su etichette identiche e ha somma zero, \(Mf=0\).
Ponendo \(g=Z^{\mathsf T}f\), abbiamo
\[
Df=\theta f+g.
\]
Applicando \(D^2+D=12I+6J-M^{\mathsf T}M\) a \(f\) e prendendo le
componenti esterne,
\[
Tg=-(\theta+1)g. \tag{4}
\]
Inoltre la (1) dà
\[
\|g\|^2=(12-\theta-\theta^2)\|f\|^2. \tag{5}
\]

I quattro hub puri hanno due possibili matrici \(K\), a meno di
rinominare i vertici. Se \(P|_A\) è un ciclo di lunghezza 4 e \(R\)
ne congiunge le coppie opposte, \(K\) è l'adiacenza di \(K_4\).
Altrimenti \(K\) è un ciclo di lunghezza 4 con pesi alternati 2 e 1:
questo comprende sia l'altro accoppiamento rispetto al ciclo di
lunghezza 4, sia due cicli di lunghezza 2 di \(P\), che devono essere
collegati trasversalmente da \(R\).

| Matrice \(K\) | Autovalori su \(\mathbf1^\perp\) | Autovalori forzati di \(T\) dalla (4) |
| --- | --- | --- |
| \(K_4\) | \(-1,-1,-1\) | \(0,0,0\) |
| Ciclo con pesi \(2,1,2,1\) | \(1,-1,-3\) | \(-2,0,2\) |

I fattori nella (5) sono rispettivamente 12, oppure 10,12,6, tutti
positivi: i tre autovettori esterni così ottenuti sono indipendenti.

## Il resto dello spettro esterno è compatibile

La matrice \(T\) ha somma di riga 8. L'indicatore del lato \(X\)
meno quello del lato \(Y\) è un autovettore di autovalore \(-2\).
Se \(L\) è il vettore che conta le lettere \(a,b,c\) in ogni
etichetta esterna, la (3) e le equazioni dei punti danno
\[
TL=15\mathbf1-2L.
\]
Quindi \(L-\frac32\mathbf1\) è un secondo autovettore di
autovalore \(-2\), indipendente dal contrasto dei lati.

Per un contrasto \(f=(f_a,f_b,f_c)\) con \(\sum_\ell f_\ell=0\),
definiamo
\[
v=\sum_\ell f_\ell\,\mathbf1_{\{\ell\text{ presente}\}},\qquad
g=\sum_\ell f_\ell\,D[T_\ell,W]^{\mathsf T}.
\]
Il sottoblocco dei tre hub decorati è \(K_3\). Le equazioni miste e
quadratiche danno
\[
Tv=-3v-g,\qquad Tg=-v.
\]
Inoltre
\[
\|v\|^2=5\|f\|^2,\quad
\|g\|^2=11\|f\|^2,\quad
\langle v,g\rangle=-2\|f\|^2.
\]
Il determinante di questo Gram è \(51\|f\|^4>0\).
Si ottengono dunque le due radici di \(t^2+3t-1\), ciascuna con
molteplicità 2.

I sottospazi fin qui descritti sono indipendenti: i contrasti puri
sono ortogonali alle righe dei punti e ai contrasti decorati; questi
ultimi sono ortogonali alla costante, al contrasto dei lati e a
\(L-\frac32\mathbf1\). Essi occupano dieci dimensioni di
\(\mathbb R^{20}\).

Sul complemento, l'estensione per zero è annullata sia da \(M\) sia
dal blocco verso gli hub. Pertanto l'identità quadratica si riduce
a \(T^2+T=12I\): gli altri dieci autovalori sono 3 oppure \(-4\).
La traccia zero forza le molteplicità 6 e 4.
In conclusione:

\[
\begin{aligned}
K=K_4:\quad
\chi_T(t)&=(t-8)(t+2)^2t^3(t^2+3t-1)^2(t-3)^6(t+4)^4;\\
K\text{ alternato}:\quad
\chi_T(t)&=(t-8)(t+2)^3t(t-2)(t^2+3t-1)^2(t-3)^6(t+4)^4.
\end{aligned}
\]

I polinomi hanno molteplicità intere e reali compatibili con le
identità. Questa derivazione non produce una contraddizione
spettrale: rimane da escludere, oppure realizzare, l'incastro intero
fra i collegamenti esterni, i vincoli sulle fasi e l'unicità dei
vicini comuni. Le (2)–(5) sono ulteriori condizioni necessarie per
questo sottocaso, non una sua soluzione.
