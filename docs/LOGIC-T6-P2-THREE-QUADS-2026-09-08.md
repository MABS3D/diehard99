# Near-star P2 con tre quad: riduzione e limite della generalizzazione

**Risultato successivo, stessa data:** il [teorema sulle etichette](LOGIC-T6-P3-CONTINUATION-2026-09-08.md)
esclude ora ogni realizzazione P2 e P3 nel grafo originale, compresi tutti
i profili misti. Le identità sul quoziente reale riportate qui restano
valide; il limite descritto riguarda quel precedente metodo. La nuova
esclusione usa il vincolo locale del grafo prima del passaggio al quoziente.

Data: 2026-09-08. Questa nota estende alcune identità della
[prova delle celle 29–31](LOGIC-T6-CELL29-2026-09-08.md) ai profili con
tre quad distribuiti sui due lati. **Non esclude i profili misti.**
È stata ottenuta leggendo le identità del corpus e ragionando
algebricamente, senza enumeratori, solver o codice matematico.

## Profilo globale

Usiamo le stesse identità del quoziente e lo stesso scheletro near-star
della [nota di esclusione](LOGIC-T6-CELL29-2026-09-08.md).
Supponiamo che l'hub abbia tipo P2:
\[
H=\{h^5,\ T=hab,\ P=hc\}.
\]
I 20 blocchi non-hub contengono ciascuno esattamente uno fra \(x,y\);
ci sono dieci blocchi per lato e ogni lettera \(a,b,c\) compare cinque
volte per lato.

Supponiamo inoltre che esistano esattamente tre quad, cioè blocchi
etichettati \(xabc\) oppure \(yabc\); il loro insieme è \(Q\).
La copertura delle coppie di lettere impone, globalmente, le seguenti
molteplicità non-hub:

| Tipo, omettendo il punto di lato | Molteplicità |
| --- | --- |
| Nessuna lettera | 1 |
| \(a,b,c\) | \(4,4,3\) |
| \(ab,ac,bc\) | \(1,2,2\) |
| \(abc\) | 3 |

Infatti i quad contribuiscono 3 alla copertura di ogni coppia.
La copertura non-hub residua è 4 per \(ab\), 5 per \(ac,bc\);
restano quindi \(1,2,2\) triple. Sottraendo queste incidenze e i tre
quad dalle dieci occorrenze di ciascuna lettera, si ottengono
\(4,4,3\) coppie. Il ventesimo blocco è privo di lettere.

Chiamiamo \(u=x\) il blocco privo di lettere, rinominando i lati se
necessario; sia \(Z\) l'unica tripla \(xab\) oppure \(yab\).
Siano \(K\) gli otto blocchi coppia contenenti \(a\) oppure \(b\), e
\[
R=\{u\}\cup\{\text{i tre blocchi coppia contenenti }c\}.
\]
La ripartizione dei quad sui lati può essere \((3,0),(2,1),(1,2)\).
Per esempio, indicando con \(k\) il numero di quad sul lato senza
bare, quel lato ha \(5-2k\) triple; quindi \(k\le2\).

## Rigidità della riga hub e identità per ogni quad

Per ogni insieme \(S\), scriviamo \(d_w(S)=\sum_{j\in S}D_{wj}\).
Poniamo \(\alpha=D_{Tu}\), \(\beta=D_{TP}\), e sia \(r_T\) il flusso di
\(T\) verso tutte le cinque triple.

Le identità usate nella nota precedente restano valide globalmente:
\[
2d_T(Q)+r_T+\beta=\alpha-1.
\]
Quindi \(d_T(Q)=0\). La somma sulle lettere \(a,b\), insieme al flusso
non-hub totale 10, dà
\[
d_T(R)=6+D_{TZ}.
\]
La presenza di esattamente due pesi 2 per riga forza \(D_{TZ}=0\) e
i pesi \(\{2,2,1,1\}\) su \(R\).

Siano \(E\) i due doppi vicini in \(R\), \(B\) i cinque vicini unitari
fuori da \(R\), e \(L=E\cup B\). Allora
\[
|L|=7,\qquad De_T=\mathbf1_R+\mathbf1_L,\qquad
\beta\in\{0,1\},\qquad P\in L\Longleftrightarrow\beta=1.
\]

Per \(w\in Q\), poniamo
\[
q_w=d_w(Q),\quad z_w=D_{wZ},\quad p_w=D_{wP},\quad s_w=D_{wu},
\]
e sia \(r_w\) il flusso verso tutte le triple.
Le somme sulle tre lettere e sulla sola lettera \(c\) danno
\[
2q_w+p_w+r_w=1+s_w,\qquad
d_w(R)=2+q_w+z_w.
\]
Poiché \(w\) e \(T\) condividono esattamente \(a,b\),
\((D^2)_{wT}=4\), e quindi
\[
d_w(L)=2-q_w-z_w. \tag{1}
\]
In particolare \(q_w\le1\): la prima identità e \(s_w\le2\) danno
\(2q_w\le3\), e si usa l'integralità. Il sottoblocco su \(Q\) è un grafo con
al massimo un singolo spigolo di peso 1; se
\[
\eta=\mathbf1_Q^{\mathsf T}D\mathbf1_Q,
\]
allora \(\eta\in\{0,2\}\).

## La riduzione globale sostituisce due contro cinque con cinque contro quattro

Poniamo \(A=K\cup\{u,Z\}\), dunque \(|A|=10\).
La somma sulle lettere \(a,b\) per un quad dà
\[
d_w(K)=6-2q_w-r_w-z_w=5-s_w+p_w-z_w.
\]
Pertanto
\[
d_w(A)=5+p_w,\qquad
d_w(A\setminus L)-d_w(L\setminus A)=3+q_w+z_w+p_w. \tag{2}
\]

Per la riga \(T\), \(d_T(K)=4-r_T=5-\alpha+\beta\).
Questi blocchi sono fuori da \(R\), quindi i pesi sono 0 o 1.
Inoltre \(u\in L\) con indicatore \(\alpha-1\), e \(Z\notin L\).
Ne segue
\[
|A\cap L|=4+\beta,\quad |A\setminus L|=6-\beta,\quad
|L\setminus A|=3-\beta. \tag{3}
\]

Se \(\beta=0\), definiamo
\[
U=(A\setminus L)\setminus\{Z\},\qquad
F=(L\setminus A)\cup\{P\}.
\]
Gli insiemi sono disgiunti, \(|U|=5\), \(|F|=4\). La (2) diventa
\[
d_w(U)-d_w(F)=3+q_w. \tag{4}
\]
Non è la relazione su due e cinque posizioni impiegata nella prova
della cella 29.

Se \(\beta=1\), l'insieme \(U=(A\setminus L)\setminus\{Z\}\) ha
quattro elementi, mentre \(L\setminus A=\{P,V\}\) per un altro blocco
\(V\). La relazione corrispondente è
\[
d_w(U)=3+q_w+2p_w+D_{wV}. \tag{5}
\]
Anche questa è una riduzione, non una contraddizione.

## I momenti dei quad misti hanno un termine aggiuntivo

Poniamo \(q=D\mathbf1_Q\). Sempre \(\sum_jq_j=30\).
Se tutti i quad sono sullo stesso lato,
\[
\sum_jq_j^2=54-\eta.
\]
Se invece la ripartizione è \(2+1\),
\[
\boxed{\ \sum_jq_j^2=58-\eta.\ } \tag{6}
\]
Infatti i quad dello stesso lato condividono quattro punti e hanno
domanda quadratica \(2-D_{ww'}\); quad di lati opposti condividono
soltanto \(a,b,c\), e hanno domanda \(3-D_{ww'}\).
Ci sono due coppie non ordinate di lati opposti: nella somma ordinata
aggiungono esattamente 4.

Questa differenza impedisce di trasferire la precedente identità di
assurdo sostituendo tacitamente ancora 54 a 58.
Nel caso \(\beta=0\), sommando (4) si ottiene
\[
q(U)-q(F)=9+\eta. \tag{7}
\]

La (7) e i momenti misti, presi da soli, sono compatibili.
Per verificarlo direttamente, nel sottocaso \(\eta=0\) si assegnino
alle 23 posizioni esterne a \(\{T\}\cup Q\):

| Posizioni | Valori |
| --- | --- |
| Le cinque di \(U\) | \(3,3,2,2,2\) |
| Le quattro di \(F\) | \(1,1,1,0\) |
| Le quattordici rimanenti | cinque 2, cinque 1, quattro 0 |

La somma è \(12+3+15=30\); la somma dei quadrati è
\(30+3+25=58\); la differenza delle somme su \(U,F\) è 9.
È una costruzione esplicita di soli valori aggregati, **non una
matrice \(D\)** né una prova di esistenza di un profilo misto.

Il limite raggiunto è dunque preciso: le identità locali (1)–(5)
restano disponibili, ma i soli aggregati (6)–(7) non danno
l'esclusione. Occorre un ulteriore vincolo che leghi i contributi
delle singole righe quad o la loro ripartizione fra i lati.

## Il momento cubico e il limite del conteggio sul 2-fattore

Per evitare un errore di normalizzazione nelle estensioni di questa nota,
con \(v=\mathbf1_Q\) e \(q=Dv\) il momento cubico corretto è
\[
q^{\mathsf T}Dq
=12\eta+6\cdot3\cdot30
 -(Mv)^{\mathsf T}(Mq)-\|q\|^2.
\]
Infatti \(Jv=3\mathbf1\), non \(\mathbf1\).
Le equazioni dei punti danno il prodotto centrale 108 se i quad sono sullo
stesso lato e 116 se sono misti. Pertanto
\[
q^{\mathsf T}Dq=
\begin{cases}
378+13\eta,&\text{stesso lato},\\
366+13\eta,&\text{lati misti}.
\end{cases}
\]
Un controllo entrywise dà anche \((D^3)_{ww}=34\) per ciascun quad,
\((D^3)_{ww'}=46+13D_{ww'}\) per quad dello stesso lato e
\(43+13D_{ww'}\) per quad di lati opposti, confermando i valori.

Se C è il 2-fattore degli archi di peso 2 e S il supporto positivo di q,
il conteggio dei gradi dà \(e_C(S)\ge2|S|-27\), e la nonnegatività dà
\(q^{\mathsf T}Dq\ge4\sum_{ij\in E(C[S])}q_iq_j\).
Questi limiti sono validi, ma con i momenti cubici corretti non producono
l'esclusione dei profili misti. L'errore di omettere il fattore 3 nel
termine con J abbasserebbe artificialmente l'energia di 360 e darebbe
una falsa contraddizione; non va usato.
