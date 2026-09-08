# Formalizzazione Lean: risultati e lacune

Data: 8 settembre 2026.

**La richiesta di formalizzare tutto non è ancora completata integralmente.**
Questa sessione aggiunge prove controllate dal kernel per numerosi passaggi
delle note di settembre e per alcuni collegamenti prima soltanto assunti.
Non produce ancora un unico teorema Lean che escluda t=27, né un'esclusione
di t=6 o di tutti i casi f=1. **t=6 rimane aperto anche nelle prove scritte.**

L'elenco dei nuovi moduli è
[deductive-modules.txt](../lean/deductive-modules.txt): **25 moduli nuovi**. I 37 moduli storici
restano separati: alcuni contengono enumerazioni e non sono stati rilanciati.
Le note matematiche originali restano documenti datati; questo registro
descrive la copertura formale attuale.

## Verifica riproducibile

Dal repository eseguire:

```sh
python3 scripts/check_lean_deductive.py
```

Il comando usa Lean **4.32.2** e Mathlib nel progetto già preparato indicato
da MATHLIB_PROJECT, predefinito $HOME/floodlean. Nell'ambiente usato qui
Mathlib è v4.32.2, revisione 905b95818eb32af7874a58b427f50c1711a5e96c.

Il [runner](../scripts/check_lean_deductive.py) compila i moduli elencati,
risolve gli import locali e controlla le dipendenze di **tutte le
dichiarazioni appartenenti a quei moduli**, incluse definizioni e
ausiliarie private. Sono consentiti soltanto propext, Classical.choice
e Quot.sound; sorryAx o un nuovo assioma causano errore. Il numero dei
teoremi nell'audit comprende ausiliarie generate da Lean, quindi non conta
risultati matematici indipendenti.

Il runner scrive l'esito congiunto in
`work/lean-formalization/logs/summary.txt` soltanto dopo il successo di
ogni compilazione e dell'audit. Un run fallito cancella il precedente
marcatore di successo. I log separati restano nella stessa directory.
La copia dell'esito archiviata con questi sorgenti è
[verification/summary.txt](../verification/summary.txt).

**Esito finale di questa sessione:** 25 moduli compilati; audit superato
su 516 dichiarazioni, delle quali 450 sono dichiarazioni di teoremi
comprese le ausiliarie. Le dipendenze sono soltanto i tre assiomi
fondazionali consentiti. I digest delle sorgenti verificate sono in
[source-sha256.json](../verification/source-sha256.json).

Non sono stati eseguiti enumeratori di grafi, scansioni di configurazioni,
LP/SAT o ricerche di assegnazioni di fase. Python coordina soltanto la
compilazione. Le tattiche aritmetiche costruiscono prove controllate dal
kernel. Espandere una matrice già esibita o sommare su un insieme finito
non genera candidati.

## Collegamenti comuni formalizzati

| Modulo | Risultato e ipotesi esatte |
| --- | --- |
| [FloodGraphFoundation](../lean/FloodGraphFoundation.lean) | Da un vero SimpleGraph.IsSRGWith 99 14 1 2 ricava A²+A=12I+2J, unicità dei vicini comuni sugli archi e matching dei vicinati. Include l'ostruzione locale di due archi con estremo comune e l'allineamento quando l'orbita comune è identificata. |
| [FloodOrbitQuotient](../lean/FloodOrbitQuotient.lean) | Definisce matrice circolante, immersione del carattere e blocco di Fourier; prova l'intertwining dalle entrate e trasferisce il polinomio. L'intertwining non è una premessa. |
| [FloodCyclicGraph](../lean/FloodCyclicGraph.lean) | Da un SRG su I × ZMod 3 invariante per traslazione ricava 33 orbite, equazione e somme di riga del quoziente reale e polinomio del carattere standard non banale. Deriva anche simmetria reale, Hermiticità, 2Hᵢᵢ=−Bᵢᵢ e trace H=−t da trace B=2t. Le coordinate dell'azione sono ancora un input. |
| [FloodCharacterBlocks](../lean/FloodCharacterBlocks.lean) | Dal singolo polinomio di H=[G−I,Y;Y*,F] ricava tutte e tre le equazioni di blocco. Prova il segno negativo di una fase doppia come complemento di un matching. |
| [FloodCharacterSpectrum](../lean/FloodCharacterSpectrum.lean) | Ricava invarianza di ker Y, autovalori 3,−4 sul kernel e trasferimento dei vettori propri da G a F. La condizione di non annullamento del vettore trasferito è dedotta dal Gram; le molteplicità complete di F restano distinte. |
| [FloodLabelMatching](../lean/FloodLabelMatching.lean), [FloodLabelMatchingBridge](../lean/FloodLabelMatchingBridge.lean) | degree_le_one_from_quotient deriva il matching delle etichette da coperture reali, supporti, norme, domanda mista reale e polinomio completo del carattere. Prova unicità della colonna, assenza di vicini comuni nello scheletro e allineamento delle fasi: **non assume l'allineamento**. |
| [FloodDoubleTriangle](../lean/FloodDoubleTriangle.lean) | Conta esattamente due entrate doppie dalle equazioni di riga; prova saturazione e disgiunzione dalla domanda di Gram; ricava le partizioni dei due insiemi ambienti da supporti effettivi e capacità. La costruzione della griglia resta distinta. |
| [FloodQuotientProjectors](../lean/FloodQuotientProjectors.lean), [FloodGraphProjectors](../lean/FloodGraphProjectors.lean) | Costruisce i proiettori sugli autospazi 3 e −4, prova idempotenza, immagine=autospazio, tracce e rango=traccia. Ricava ranghi/dimensioni 24/8 per trace B=54 e 18/14 per trace B=12. Il secondo modulo collega i ranghi al vero SRG in coordinate cicliche, lasciando soltanto la traccia come ipotesi ulteriore. |

Non è ancora costruita da un automorfismo astratto l'equivalenza con
I × ZMod 3 e la divisione delle orbite in triangoli e indipendenti con
tutte le restrizioni sulle entrate. Avere due teoremi con ipotesi compatibili
non formalizza da solo la loro composizione: servono le costruzioni e le
specializzazioni.

In particolare i nuovi proiettori risolvono una parte delle lacune
spettrali annotate nelle prime versioni delle mappe dettagliate. Non
completano il trasferimento fra i blocchi H e K della prova t=27, né
la classificazione CGSS: il rango otto di un proiettore non è, da solo,
la rappresentazione in otto dimensioni del diverso Gram usato lì.

## Registro delle note di settembre

“Parziale” significa che esistono lemmi compilati, ma non ancora un
enunciato che ricavi tutta la conclusione dalle sole ipotesi iniziali
della nota. Le mappe dettagliate indicano firme e interfacce mancanti.

| Nota | Copertura aggiunta | Passaggi ancora esterni |
| --- | --- | --- |
| [t=27 e relativo audit](LOGIC-T27-2026-09-07.md) | Quattro moduli FloodT27*: Gram/PSD, kernel, meccanismo di rango, Cauchy, rigidità, Parseval, positività e conteggi. [Dettaglio](LEAN-COVERAGE-T27-2026-09-08.md). | CGSS, costruzioni dei proiettori, rappresentazione in radici, cornice locale, riduzioni dei cicli. Nessuna esclusione completa Lean. |
| [f=1, parità](LOGIC-F1-2026-09-07.md) | Ortogonalità dalle matrici E,C, tipi di segni e almeno due fibre cross. [Dettaglio](LEAN-COVERAGE-F1-EMPTY-2026-09-08.md). | Costruzione delle differenze, supporti, normalizzazione, collegamento a H, corollari k8-5/k8-9 e classificazione bipartita. |
| [Cella 29, 7 settembre](LOGIC-CELL29-2026-09-07.md) | Flusso e Gram in FloodNewCell29. | Estrazione del profilo e delle famiglie. |
| [Celle 29–31](LOGIC-T6-CELL29-2026-09-08.md) | Entrambi i meccanismi finali; momenti 30/54 dal quoziente; contraddizione su insiemi effettivi. [Dettaglio](LEAN-COVERAGE-CELL-P1-FLAGS-2026-09-08.md). | Rigidità iniziale, costruzione degli insiemi e trasporto alle altre celle. |
| [Riduzione P3](LOGIC-T6-NEARSTAR-2026-09-08.md) | Conseguenza di impossibilità del lift tramite il nuovo matching, dai suoi input di quoziente. | Non ritrascritta l'intera classificazione intermedia dei tre disegni reali. |
| [P2, tre quad](LOGIC-T6-P2-THREE-QUADS-2026-09-08.md) | Matching per l'ostruzione al lift e parte dei momenti nella cella 29. | Non ritrascritti tutti i profili intermedi del solo quoziente reale. |
| [Matching P2/P3](LOGIC-T6-P3-CONTINUATION-2026-09-08.md) | Prova completa dalle ipotesi esplicite del quoziente in FloodLabelMatchingBridge; ostruzione locale sul vero grafo. | Costruzione delle orbite/etichette e specializzazione ai near-star. |
| [Scheletri piccoli](LOGIC-T6-SKELETON-OBSTRUCTIONS-2026-09-08.md) | Conteggi d'incidenza e ostruzioni C5, K2,3 e C4. [Dettaglio](LEAN-COVERAGE-SKELETON-2026-09-08.md). | Coperture dal quoziente, famiglia degli archi C5, formule con attacchi esterni e dominazione dei triangoli. |
| [Quoziente complesso e gain](LOGIC-T6-GAINS-2026-09-08.md) | Costruzione dei caratteri, polinomi ed equazioni di blocco. | Classificazione delle fasi K3,3, congruenze e normalizzazioni. |
| [Continuazione K3,3](LOGIC-T6-K33-CONTINUATION-2026-09-08.md) | Invarianza, equazione sul kernel e trasferimento dei vettori propri. | Nonsingolarità delle matrici cubiche ammesse, tre settori, molteplicità, coppie proporzionali e gain. |
| [Flag K3,3](LOGIC-T6-K33-R3-FLAGS-2026-09-08.md) | Ledger d'incidenza, secondo momento, intervallo 48–57 e divisibilità in FloodNewFlags. | Costruzione del modello affine e delle tre classi dal gain di Fourier. |
| [Flag locali](LOGIC-T6-K33-R3-LOCAL-2026-09-08.md) | Capacità su insiemi effettivi e limite 54 dalla saturazione specificata. | Propagazione dei triangoli e ricavo delle capacità geometriche. |
| [Hub P1](LOGIC-T6-P1-HUB-2026-09-08.md) | Vera permutazione senza punti fissi e formula R+P+Pᵀ dalle adiacenze di fase. | Gauge, unicità dei vicini di fase da μ=2 e matching di fase zero. |
| [Puri chiusi P1](LOGIC-T6-P1-CLOSED-PURE-HUBS-2026-09-08.md) | pure_saturation_from_gram ricava due vicini puri per colonna dai momenti del Gram. | Riduzione a quel Gram, identificazione K4/M12, regolarità e spettri esterni. |
| [Incastro M12](LOGIC-T6-P1-M12-INTERLOCK-2026-09-08.md) | Partner unici su etichette di coppie implicano grado due; chiusura delle componenti sature. | M12, distanze, insieme dei 48 vertici e derivazione geometrica dei partner. |
| [Triangoli doppi e griglia](LOGIC-T6-DOUBLE-TRIANGLE-GRID-2026-09-08.md) | Saturazione e partizioni; unicità esterna per sottografi saturi; radici distinte dei triangoli. | Assemblaggio dal triangolo di D, coordinate della griglia, nove fibre e capacità m−e≤5. |
| [Fasi della griglia P1](LOGIC-T6-P1-GRID-PHASE-2026-09-08.md) | Somma nelle fibre di fase e allineamento α=0 da capacità e iniettività. | Ricavo geometrico delle ipotesi, forma t_r=d−r e componente C6. |
| [Etichette complete](LOGIC-T6-EMPTY-FULL-LABELS-2026-09-08.md) | q≤3 da supporti ed equazione quadratica specializzata; molteplicità cubiche. | Forma normale affine delle sei righe e collegamento completo alle fasi/griglia. |
| [Tre etichette complete](LOGIC-T6-EMPTY-THREE-COMPLETE-CONTINUATION-2026-09-08.md) | Hall, intersezioni O, residuo indipendente impossibile, taglie 3/3/4/4 e blocco 4×4 esatto. | Estrazione da MD, matching residuo e assemblaggio di P4 disgiunto da K2. |
| [Fasi singleton](LOGIC-T6-EMPTY-SINGLETON-PHASES-2026-09-08.md) | Molteplicità cubiche su Finset, Gram complesso e contraddizione bilanciata 3+1 dai prodotti indicati. | Normalizzazioni, alternative delle colonne e identificazione geometrica dei prodotti. |
| [Prisma meno uno spigolo](LOGIC-T6-PRISM-MINUS-EDGE-2026-09-08.md) | Da 17 molteplicità e tutte le equazioni d'incidenza ricava tabella, due profili e vera involuzione di reversal. | Deduzione dei tipi e delle equazioni dal grafo. Entrambi i profili soddisfano i conteggi: non sono esclusi. |

## Lacune storiche

Il lavoro non ricertifica tutto il manoscritto né tutti i risultati
di agosto. Restano i collegamenti spettrali e le specializzazioni
segnalate da FloodSpectrumCore, le molteplicità complete e il limite di
traccia del vecchio FloodBridges, il limite f≤17 dell'involuzione e
l'applicazione al grafo delle restrizioni sugli ordini primi nel teorema
astratto di composizione. I certificati storici mancanti non sono stati
ricostruiti o sostituiti con assiomi.

L'ostacolo più ampio per l'esclusione Lean di t=27 è la classificazione
di Cameron–Goethals–Seidel–Shult usata nella prova scritta: non è stata
trovata nella Mathlib locale. Formalizzarla richiede un lavoro distinto
su radici e grafi con minimo autovalore −2. **Non è l'unica lacuna:**
restano anche le costruzioni indicate nella mappa t=27.
