# P1, sottocaso \(K_4\): incastro degli esterni con la scala di Möbius

Data: 2026-09-08. Questa nota aggiunge vincoli geometrici al sottocaso
dei quattro hub puri chiusi sotto \(P\), con quoziente \(K_4\).
**Non esclude ancora questo sottocaso.** Nessuna enumerazione,
solver o esecuzione di codice matematico è stata utilizzata.

Usiamo il risultato della
[nota sui quattro hub puri](LOGIC-T6-P1-CLOSED-PURE-HUBS-2026-09-08.md):
ogni vertice dei venti orbiti esterni ha esattamente due vicini puri.
Qui chiamiamo \(W\) l'insieme dei loro 60 vertici nel grafo originale.
Ogni vertice di \(W\) ha otto vicini in \(W\), dalle somme di flusso
3 sul proprio lato e 5 sull'altro.

## Codifica dei vertici esterni mediante coppie pure

Il sottografo sui dodici vertici puri è
\[
G=C_{12}+\{\{i,i+6\}:i\in\mathbb Z/12\mathbb Z\}.
\]
L'automorfismo di ordine 3 agisce come \(i\mapsto i+4\).
Gli spigoli del ciclo provengono da \(P\), quelli diametrali da \(R\).
Per \(z\in W\), indichiamo con \(e(z)\) la coppia dei suoi vicini puri.

Per una coppia pura a distanza ciclica \(d\), il numero di vertici
esterni che realizzano quella coppia è:

| Distanza \(d\) | Molteplicità della coppia |
| --- | --- |
| \(1,2,3\) | 1 |
| \(4\) | 2 |
| \(5,6\) | 0 |

Infatti i numeri di vicini comuni dentro \(G\), per \(d=1,\ldots,6\),
sono rispettivamente \(0,1,0,0,2,0\).
Le coppie a distanza 3 condividono inoltre un vertice dell'orbita
triangolare \(h\); gli spigoli a distanza 6 hanno già quel vertice
come unico vicino comune. Le condizioni \(\lambda=1,\mu=2\) danno
la tabella. Le dodici coppie a ciascuna distanza \(1,2,3,4\)
forniscono \(12+12+12+24=60\) vertici esterni.

I due vertici che realizzano una stessa coppia a distanza 4 sono
nonadiacenti e non hanno altri vicini comuni, perché condividono già
i loro due vicini puri. In particolare i loro vicinati esterni sono
disgiunti.

## Un 2-fattore obbligatorio su 48 vertici esterni

Consideriamo gli spigoli \(zz'\) di \(W\) per i quali
\(e(z)\cap e(z')\ne\varnothing\).
Ogni simile spigolo ha un solo vicino puro comune, che è già il suo
unico vicino comune nel grafo.

Se \(e(z)\) è uno spigolo di \(G\), i due vicini puri sono già
accoppiati nel vicinato di \(z\), che induce un accoppiamento perfetto.
Nessun altro vicino di \(z\) può dunque essere adiacente a uno di
questi due vertici puri. **Un vertice esterno di tipo \(d=1\) non
è incidente ad alcuno degli spigoli considerati.**

Se invece i due vicini puri \(p,q\) di \(z\) sono nonadiacenti,
ciascuno deve essere accoppiato con un altro vicino di \(z\).
Questi partner sono esterni. Per esempio, nel vicinato di \(p\),
il vertice \(h\) è già accoppiato al vicino diametrale di \(p\),
e ciascuno dei due vicini di ciclo è già accoppiato al vertice
esterno che completa quel particolare spigolo di \(G\).
Il vertice \(z\), non essendo uno di questi completamenti, deve
essere accoppiato con un altro esterno.

I due partner, uno per \(p\) e uno per \(q\), sono distinti:
un partner comune condividerebbe entrambi i puri con \(z\), rendendo
impossibile l'adiacenza. Non esistono altri partner, per \(\lambda=1\).
Quindi:

\[
\boxed{\ \text{Gli spigoli esterni con un puro comune formano un
2-fattore sui 48 vertici di tipi }d=2,3,4.\ }
\]

Questo 2-fattore ha 48 spigoli ed è invariante sotto l'automorfismo.
Non ha cicli di lunghezza 3: un simile triangolo darebbe a ciascuno
dei suoi spigoli un vicino comune esterno oltre al puro già comune.
Non contiene spigoli tra vertici della stessa orbita esterna, poiché
tali orbite sono indipendenti.

Equivalentemente, è una decomposizione in circuiti del multigrafo
su dodici vertici puri con uno spigolo per ciascuna coppia a distanza
2 o 3 e due spigoli per ciascuna coppia a distanza 4. Questo
multigrafo ha grado 8. In ciascun suo vertice gli otto spigoli
incidenti sono accoppiati; le coppie indicano le transizioni dei
circuiti. Le transizioni non possono accoppiare due copie della
stessa coppia pura.

## Quando una coppia duplicata chiude un triangolo di pesi 2

A livello del quoziente, per ciascun hub puro \(A\) ci sono
esattamente due orbiti esterni \(U,V\) con
\[
D_{AU}=D_{AV}=2.
\]
Essi sono le due orbite che realizzano le coppie duplicate dentro
l'orbita pura \(A\). Siano \(S_U,S_V\) le loro etichette e
\(s=|S_U\cap S_V|\). L'identità quadratica dà
\[
4+D_{UV}\le6-s,
\qquad\text{quindi}\qquad D_{UV}\le2-s. \tag{1}
\]

Supponiamo ora \(D_{UV}=2\).
La (1) forza \(s=0\). In ciascuna delle tre coppie di righe
\((A,U),(A,V),(U,V)\), il terzo orbito contribuisce già 4 al
prodotto di righe, saturando la domanda quadratica.
I tre supporti di riga fuori da \(\{A,U,V\}\) sono quindi disgiunti.

Le due entrate di peso 2 di ogni riga sono entrambe interne al
triangolo. Tutti i pesi esterni di queste righe sono dunque 0 o 1,
e i loro supporti hanno cardinalità
\[
9,\qquad10-|S_U|,\qquad10-|S_V|.
\]
Sono contenuti nelle altre 24 posizioni del blocco \(D\), perciò
\[
29-|S_U|-|S_V|\le24.
\]
Le etichette sono disgiunte e non contengono \(h\), dunque
\(|S_U|+|S_V|\le5\). Ne segue l'uguaglianza:
\[
\boxed{\ S_U\mathbin{\dot\cup}S_V=\{x,y,a,b,c\},\qquad
|S_U|+|S_V|=5.\ } \tag{2}
\]
I supporti esterni partizionano tutte le 24 posizioni. Ogni altro
orbito non triangolare ha quindi esattamente un collegamento di
peso 1 verso \(\{A,U,V\}\). La (2) dà la stessa proprietà per ogni
orbito triangolare.

## Conseguenza nel grafo originale: una griglia regolare di nove vertici

I nove vertici degli orbiti \(A,U,V\) inducono un grafo 4-regolare.
Per ogni suo arco fra due orbiti, i due insiemi di due vicini nel
terzo orbito si intersecano; la condizione \(\lambda=1\) forza
esattamente un vicino comune interno.
Per ciascun vertice, i quattro nonvicini interni ricevono in totale
otto cammini di lunghezza 2; essendo ciascuna domanda al massimo 2,
tutti ne ricevono esattamente due.

Il sottografo è quindi una \(\operatorname{srg}(9,4,1,2)\), cioè la
griglia \(3\times3\). Si può vederlo direttamente indicizzando i
vertici dei tre orbiti mediante i rispettivi nonvicini nel terzo:
tra due orbiti si è adiacenti precisamente quando gli indici
sono diversi. Su \(\mathbb F_3^2\), il cambio di coordinate
\((a,b)\mapsto(a+b,a-b)\) identifica questo grafo con la griglia.

Inoltre **ciascuno degli altri 90 vertici ha esattamente un vicino
nella griglia**, per la partizione appena dimostrata.
I 90 vertici si dividono in nove fibre di dieci, secondo questo
vicino. Per un vertice di una fibra:

* ha un vicino nella propria fibra;
* ha un vicino in ogni fibra il cui punto di griglia è adiacente
  al proprio;
* ha due vicini in ogni fibra il cui punto di griglia è nonadiacente
  al proprio.

Il primo punto è un accoppiamento perfetto su ogni fibra; gli altri
due seguono applicando \(\mu=2\) al vertice esterno e al punto della
griglia che indicizza la fibra.

La nota non esclude l'esistenza di questa estensione della griglia.
Essa isola un ramo concreto: se nessuna coppia duplicata è collegata
con peso 2, restano i casi \(D_{UV}=0,1\); se una lo è, l'intera
estensione a nove fibre è obbligatoria.
