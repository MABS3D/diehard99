# P1 con quattro hub puri chiusi: una fase forzata nel ramo griglia

Data: 2026-09-08. Prova geometrica, senza enumeratori, solver,
scansioni di configurazioni o esecuzione di codice matematico.
**La nota non esclude il ramo griglia né chiude P1.**

## Impostazione

Usiamo il near-star P1 con orbiti triangolari \(h,x,y,a,b,c\).
I sette hub sono quattro orbiti puri di etichetta \(\{h\}\) e
\(T_a,T_b,T_c\), di etichette \(\{h,a\},\{h,b\},\{h,c\}\).
Le fasi sono quelle della
[nota sugli hub](LOGIC-T6-P1-HUB-2026-09-08.md):
\[
h_i-p_i\quad(p=x,y,a,b,c),\qquad
h_i-T_{\ell,i},\qquad \ell_i-T_{\ell,i}.
\]
Supponiamo che i quattro puri siano chiusi sotto \(P\) e che il loro
quoziente sia \(K_4\). In particolare \(P\) è un ciclo sui tre hub
decorati. Orientandone i nomi, i triangoli effettivi su questi ultimi
sono
\[
\{T_{a,j},T_{b,j+1},T_{c,j+2}\},
\qquad j\in\mathbb F_3. \tag{1}
\]

La [saturazione dei quattro puri](LOGIC-T6-P1-CLOSED-PURE-HUBS-2026-09-08.md)
impone che ogni orbito esterno abbia due vicini puri e \(4-m\)
vicini fra \(T_a,T_b,T_c\), dove \(m\) è la cardinalità dell'etichetta.

Supponiamo inoltre che un puro \(A\) appartenga a un triangolo di
pesi 2 con due orbiti esterni \(U,V\):
\[
D_{AU}=D_{AV}=D_{UV}=2.
\]
Per la [riduzione generale alla griglia](LOGIC-T6-DOUBLE-TRIANGLE-GRID-2026-09-08.md),
i loro nove vertici inducono una griglia e le etichette
partizionano i sei punti.

Fissiamo il sottocaso
\[
S_A=\{h\},\qquad S_U=\{x\},\qquad S_V=\{y,a,b,c\}. \tag{2}
\]
La conclusione vale anche scambiando \(x,y\).
Scegliamo \(A_i\) adiacente a \(h_i\) e numeriamo \(U,V\) mediante
i matching mancanti nella griglia:
\[
A_i\not\sim U_i,\quad A_i\not\sim V_i,\quad U_i\not\sim V_i.
\]
Fra orbiti distinti della griglia tutti gli altri collegamenti
sono presenti. Queste numerazioni sono coerenti con
\(\sigma:i\mapsto i+1\), poiché i matching mancanti sono invarianti.

## Il collegamento con l'ancora nuda è allineato

Scriviamo
\[
U_i\sim x_{i+\alpha},\qquad \alpha\in\mathbb F_3.
\]
Il quad \(V\) non ha vicini nei tre hub decorati. Ogni hub decorato,
essendo fuori dalla griglia e non adiacente ad \(A\), ha esattamente
un vicino nella griglia, necessariamente in \(U\). Dunque
\[
D_{U,T_a}=D_{U,T_b}=D_{U,T_c}=1.
\]
Esistono fasi \(t_a,t_b,t_c\) tali che
\[
N(U_i)\cap T_\ell=\{T_{\ell,i+t_\ell}\}.
\]

Per \(j\in\mathbb F_3\), i vertici \(h_j,U_i\) sono nonadiacenti.
I loro vicini comuni sono precisamente:

* \(A_j\), se \(j\ne i\);
* \(x_{i+\alpha}\), se \(j=i+\alpha\);
* i vicini decorati \(T_{\ell,j}\) di \(U_i\).

L'elenco è completo: \(U\) ha la sola etichetta \(x\), ha tutti
i suoi vicini puri in \(A\), e gli altri vicini di \(h_j\) sono
i vertici dei tre hub decorati della fase \(j\).
La condizione \(\mu=2\) dà
\[
\#\{\ell:t_\ell=j-i\}
=1+[j=i]-[j=i+\alpha]. \tag{3}
\]

Se \(\alpha=0\), la (3) impone il multinsieme
\(\{t_a,t_b,t_c\}=\{0,1,2\}\).
Se invece \(\alpha\ne0\), impone
\[
\{t_a,t_b,t_c\}=\{0,0,-\alpha\}. \tag{4}
\]

Mostriamo che la (4) è impossibile. Il vertice \(T_{\ell,k}\) ha
come unico vicino nella griglia il punto \(U_{k-t_\ell}\).
Pertanto le radici nella griglia dei tre vertici del triangolo (1)
hanno indici
\[
j-t_a,\qquad j+1-t_b,\qquad j+2-t_c. \tag{5}
\]
Con la (4), due dei tre indici sono i rispettivi valori non
modificati fra \(j,j+1,j+2\); il terzo è cambiato di una quantità
non nulla. Deve quindi coincidere con uno degli altri due.

Due vertici adiacenti del triangolo avrebbero allora due vicini
comuni: il terzo vertice del triangolo e la loro radice nella
griglia. Questo viola \(\lambda=1\).

Abbiamo dunque provato
\[
\boxed{\quad U_i\sim x_i.\quad} \tag{6}
\]
La fase zero qui è rispetto alla numerazione simultaneamente fissata
da \(h_i-A_i\) e dai matching mancanti della griglia; non è una
rinumerazione libera di \(U\).

## Anche le tre fasi decorate hanno una forma precisa

Indichiamo \(a,b,c\) con \(r=0,1,2\), nell'ordine del ciclo (1).
La (3) e la (6) dicono che \(r\mapsto t_r\) è una permutazione
di \(\mathbb F_3\). Qualunque tale permutazione ha forma
\(t_r=\varepsilon r+d\), con \(\varepsilon\in\{1,-1\}\):
fissate le immagini di 0 e 1, la terza è forzata.

La (5) deve avere tre indici distinti, quindi anche
\(r\mapsto r-t_r\) è una permutazione. Ciò esclude
\(\varepsilon=1\) e forza
\[
\boxed{\quad t_r=d-r,\qquad d\in\mathbb F_3.\quad} \tag{7}
\]
La sola simmetria utilizzata è l'automorfismo dato \(\sigma\);
non si è imposto alcun gruppo aggiuntivo alla realizzazione.

## Un componente del 2-fattore dei puri

Per completezza, il triangolo di pesi 2 ha anche una conseguenza
diretta per il
[2-fattore sui 48 esterni](LOGIC-T6-P1-M12-INTERLOCK-2026-09-08.md).
I sei vertici di \(U\cup V\) hanno come coppie pure
\[
N(U_i)\cap A=N(V_i)\cap A=A\setminus\{A_i\}.
\]
Per \(i\ne j\), l'arco \(U_iV_j\) ha un solo puro comune.
Il grafo su \(U\cup V\) è \(K_{3,3}\) meno un matching, cioè
un ciclo di lunghezza 6. Ogni suo vertice ha già entrambi i
partner richiesti nel 2-fattore. Questo ciclo è quindi un intero
componente, senza spigoli del 2-fattore verso gli altri 42 vertici.
Questa conclusione vale per qualunque partizione delle etichette
del triangolo di pesi 2, non soltanto per la (2).

## Limite del risultato

La (6) elimina l'eventuale fase non nulla dell'ancora nuda nel
sottocaso (2), e la (7) determina la disposizione dei tre matching
decorati a meno di un parametro. Restano possibili queste fasi
allineate e le partizioni delle cinque etichette esterne di
cardinalità \(2+3\).

Non si è ottenuta una contraddizione sugli spigoli fra gli altri
81 vertici fuori dalle due griglie. In particolare, il ciclo
isolato di lunghezza 6 lascia un 2-fattore residuo su 42 vertici;
questa decomposizione, da sola, non viola alcuna delle condizioni
provate. Il ramo griglia dei quattro hub puri chiusi rimane aperto.

L'elenco dei vicini comuni, il passaggio dalle fasi alle radici dei
triangoli, la forma (7) e il componente C6 sono stati ricontrollati
indipendentemente da un altro agente AI. Si tratta di un controllo
matematico, non di formalizzazione Lean o revisione umana esterna.
