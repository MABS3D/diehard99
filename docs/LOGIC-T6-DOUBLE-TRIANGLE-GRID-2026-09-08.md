# t=6: triangoli di peso 2, griglia indotta e capacità delle fibre

Data: 2026-09-08. Deduzione sul grafo originale e sulle identità del
quoziente. Nessuna enumerazione, solver o esecuzione di codice matematico.
La conclusione è condizionale: **la nota non esclude tali triangoli e
non chiude t=6 o il near-star P1.**

## Ipotesi e identità utilizzate

Sia \(\Gamma\) una \(\operatorname{srg}(99,14,1,2)\) con un automorfismo
\(\sigma\) di ordine 3, senza punti fissi. Supponiamo che sei orbite siano
triangoli e che le altre 27 siano indipendenti.

Sia \(N\) lo scheletro sui sei orbiti triangolari, \(M\) la matrice
binaria delle loro incidenze con gli orbiti indipendenti, e \(D\) il
blocco del quoziente sui 27 orbiti indipendenti. Per una sua colonna
\(A\), scriviamo \(S_A\) per l'etichetta, ossia l'insieme degli orbiti
triangolari incidenti, e \(m_A=|S_A|\). Si utilizzano
\[
D^2+D=12I+6J-M^{\mathsf T}M,\qquad
D\mathbf1=14\mathbf1-M^{\mathsf T}\mathbf1.
\]
Si usa inoltre
\[
MM^{\mathsf T}=6J+6I-5N-N^2.
\]
In particolare, per colonne distinte,
\[
(D^2)_{AB}=6-|S_A\cap S_B|-D_{AB},
\]
mentre ogni riga ha esattamente due entrate di peso 2. Quest'ultimo
fatto segue sottraendo la somma di riga \(14-m_A\) dalla somma dei
quadrati \(18-m_A\), poiché le entrate appartengono a \(\{0,1,2\}\).

Supponiamo che tre colonne \(A,B,C\) soddisfino
\[
D_{AB}=D_{AC}=D_{BC}=2. \tag{1}
\]

## Le tre etichette partizionano tutti i sei punti

Nel prodotto delle righe \(A,B\), la colonna \(C\) contribuisce già 4.
La domanda quadratica è \(4-|S_A\cap S_B|\). Quindi
\[
S_A\cap S_B=\varnothing
\]
e non vi sono altre contribuzioni al prodotto. Lo stesso vale per
le altre due coppie: le tre etichette sono disgiunte e i supporti
delle tre righe fuori da \(\{A,B,C\}\) sono disgiunti.

Tutte le entrate esterne positive di queste righe sono 1, poiché le
due entrate di peso 2 sono già in (1). I tre supporti esterni hanno
cardinalità \(10-m_A,10-m_B,10-m_C\) e stanno nelle altre 24 colonne:
\[
30-m_A-m_B-m_C\le24.
\]
La disgiunzione delle etichette dà l'altra disuguaglianza,
\(m_A+m_B+m_C\le6\). Entrambe sono dunque uguaglianze:
\[
\boxed{\quad S_A\mathbin{\dot\cup}S_B\mathbin{\dot\cup}S_C
       =V(N).\quad} \tag{2}
\]
Ogni altra colonna di \(D\) ha esattamente un collegamento verso
\(\{A,B,C\}\), di peso 1. Ogni orbito triangolare è incidente a
esattamente uno dei tre orbiti, per la (2).

## I nove vertici inducono una griglia

Fra due dei tre orbiti il collegamento di peso 2 è il complemento
di un accoppiamento perfetto. Numeriamo i vertici dei tre orbiti in
modo che gli accoppiamenti mancanti fra \(A,B\) e fra \(A,C\) siano
\[
A_iB_i,\qquad A_iC_i \qquad (i\in\mathbb F_3).
\]
I vertici \(B_i,C_i\) hanno allora già due vicini comuni in \(A\).
Non possono essere adiacenti, per \(\lambda=1\). Quindi anche il terzo
accoppiamento mancante è \(B_iC_i\).

Il grafo indotto ha vertici \((t,i)\in\mathbb F_3^2\), dove \(t\)
distingue i tre orbiti, e adiacenza
\[
(t,i)\sim(t',i')\quad\Longleftrightarrow\quad
t\ne t'\ \hbox{e}\ i\ne i'.
\]
Il cambio di coordinate \((t,i)\mapsto(t+i,t-i)\) lo identifica con
la griglia \(3\times3\), cioè la \(\operatorname{srg}(9,4,1,2)\).
Indichiamo questa griglia con \(K\).

Ogni vertice fuori da \(K\) ha esattamente un vicino in \(K\).
Oltre alla (2), lo si vede direttamente: ogni coppia di vertici di
\(K\) ha già tutti i suoi vicini comuni dentro \(K\), dunque un
vertice esterno può avervi al massimo un vicino. I
\(9(14-4)=90\) spigoli uscenti e i 90 vertici esterni forzano
l'uguaglianza per tutti.

## Fibre, triangoli invarianti e capacità

Per \(v\in K\), sia \(F_v\) la fibra dei suoi dieci vicini esterni.
Ogni fibra induce un accoppiamento perfetto: per \(z\in F_v\),
l'unico vicino comune di \(z,v\) è l'unico vicino di \(z\) in \(F_v\).
Per \(w\ne v\), applicando \(\mu=2\) alla coppia nonadiacente \(z,w\),
si ottiene
\[
|N(z)\cap F_w|=2-[v\sim w].
\]

Un triangolo interamente fuori da \(K\) ha tre radici distinte in
\(K\). Infatti due suoi vertici nella stessa fibra sarebbero adiacenti
con due vicini comuni: la radice e il terzo vertice del triangolo.
Per un triangolo che è un'orbita di \(\sigma\), le tre radici
costituiscono inoltre un'orbita di \(\sigma\) in \(K\); sono quindi
tre punti indipendenti. Questa ultima conclusione riguarda i
triangoli invarianti, non triangoli esterni arbitrari.

Fissiamo \(v\) nell'orbita \(A\). Fra i dieci vertici di \(F_v\), i
vicini appartenenti ai sei orbiti triangolari sono \(m_A\).
Il grafo che essi inducono ha precisamente
\(e_A=e(N[S_A])\) spigoli e grado massimo 1.

Per verificarlo, un collegamento tra due orbiti triangolari è un
accoppiamento. Se entrambi gli orbiti appartengono a \(S_A\), per
ogni vertice di \(A\) i due vicini devono essere adiacenti: infatti
per due punti adiacenti \(p,q\) dello scheletro,
\((MM^{\mathsf T})_{pq}=1-(N^2)_{pq}\). La presenza della colonna
\(A\) forza \((N^2)_{pq}=0\) e rende \(A\) l'unica colonna
contenente entrambi. Il vicino comune di ciascun arco tra i due
orbiti deve dunque appartenere ad \(A\); i collegamenti verso
\(A\) sono accoppiamenti, perciò i due vicini di ogni suo vertice
sono gli estremi di tale arco. Tutti
gli spigoli di \(N[S_A]\) si ritrovano quindi fra i vicini di \(v\).
Il grado massimo 1 segue dal fatto che il vicinato di \(v\) è un
accoppiamento.

I \(2e_A\) vertici già accoppiati non richiedono altri partner.
Gli altri \(m_A-2e_A\) devono essere accoppiati a vertici fra i
\(10-m_A\) rimanenti nella fibra. Pertanto
\[
m_A-2e_A\le10-m_A,
\qquad
\boxed{\quad m_A-e(N[S_A])\le5.\quad} \tag{3}
\]
La stessa disuguaglianza vale per \(B,C\). Per esempio, esclude
un blocco di sei punti con sottografo indotto privo di spigoli.
Nel profilo near-star P1 le etichette hanno cardinalità al massimo 4,
perciò la (3), isolatamente, non dà un'esclusione.

## Nel near-star: due griglie disgiunte

Nel near-star, gli orbiti triangolari \(h,x,y\) sono collegati da
accoppiamenti allineati, come dimostrato nella
[nota P1 sugli hub](LOGIC-T6-P1-HUB-2026-09-08.md).
I loro nove vertici inducono già una griglia \(K_0\): l'adiacenza
è data dall'appartenenza allo stesso orbito oppure alla stessa fase.
Questa griglia è disgiunta da \(K\).

Qualunque griglia indotta di nove vertici ha la proprietà di
dominazione unica dimostrata sopra. Quindi gli spigoli fra \(K_0\)
e \(K\) costituiscono un accoppiamento perfetto \(f:K_0\to K\).
Esso commuta con \(\sigma\). Non è un isomorfismo delle due griglie:
in \(K_0\) le orbite di \(\sigma\) sono triangoli, mentre in \(K\)
sono insiemi indipendenti.

Identifichiamo i punti delle due griglie mediante \(f\), e siano
\(A_0,A_1\) le loro matrici di adiacenza sui medesimi nove indici.
Ogni altro vertice, fra i rimanenti 81, ha una radice in ciascuna
griglia. Sia \(C_{ij}\) il numero di quelli con radici
\(i\in K_0\) e \(f(j)\in K\). Le condizioni sui vicini comuni danno
esattamente
\[
\boxed{\quad C=2J-I-A_0-A_1.\quad} \tag{4}
\]
Infatti per \(i=j\) le due radici sono adiacenti e non hanno vicini
comuni nelle due griglie, dunque \(C_{ii}=1\). Per \(i\ne j\) sono
nonadiacenti; i loro vicini comuni nelle griglie sono in numero
\((A_0)_{ij}+(A_1)_{ij}\), e la domanda residua è la (4).
Ogni riga e colonna di \(C\) ha somma 9.

La (4) è compatibile con entrate nonnegative e con i conteggi
obbligatori. Un esempio per questi soli dati è
\(A_1=J-I-A_0\): il complemento della griglia è ancora una griglia,
come mostra il cambio di coordinate precedente. La stessa azione
che ha tre orbite triangolari per \(A_0\) le ha indipendenti per
\(A_1\), e la (4) dà semplicemente \(C=J\). Questo esempio non
specifica gli spigoli fra gli 81 vertici rimanenti e non è una
realizzazione di \(\Gamma\).

Non è stato dimostrato che il matching \(f\) debba
preservare l'adiacenza. Proprio questo passaggio non può essere
assunto: se si potesse provarlo in queste ipotesi, l'incompatibilità
fra i due tipi di orbite di \(\sigma\) darebbe una contraddizione.
Le identità qui provate, da sole, non forniscono quel passaggio.
