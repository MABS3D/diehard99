# Copertura Lean: cella 29, P1, flag K33, prisma e proiettori

Data: 2026-09-08.

I primi sette moduli elencati sotto importano soltanto Mathlib;
FloodGraphProjectors importa FloodCyclicGraph e FloodQuotientProjectors.
La verifica avviene con Lean 4.32.2 nell'ambiente $MATHLIB_PROJECT,
eseguendo lake env lean sul percorso assoluto di ogni file, con gli
olean del progetto disponibili in LEAN_PATH per gli import locali.

* [FloodNewCell29.lean](../lean/FloodNewCell29.lean)
* [FloodNewP1.lean](../lean/FloodNewP1.lean)
* [FloodNewP1Hub.lean](../lean/FloodNewP1Hub.lean)
* [FloodNewP1Pairs.lean](../lean/FloodNewP1Pairs.lean)
* [FloodNewFlags.lean](../lean/FloodNewFlags.lean)
* [FloodNewPrismProfiles.lean](../lean/FloodNewPrismProfiles.lean)
* [FloodQuotientProjectors.lean](../lean/FloodQuotientProjectors.lean)
* [FloodGraphProjectors.lean](../lean/FloodGraphProjectors.lean)

Non si usano sorry, admit, nuove dichiarazioni axiom, native_decide o
enumerazioni di configurazioni. Le tattiche aritmetiche producono termini
di prova controllati da Lean; non si importano verdetti di LP, SAT o altri
solver esterni.

**La compilazione certifica gli enunciati con le ipotesi esplicite dei
file. Non costituisce ancora una formalizzazione completa delle note
geometriche, né una dimostrazione della chiusura di t=6.**

## 1. Cella 29

Riferimento:
[LOGIC-T6-CELL29-2026-09-08.md](LOGIC-T6-CELL29-2026-09-08.md).
Namespace: FloodNewCell29.

| Parte della prova | Teoremi |
| --- | --- |
| Nonnegatività intera di \((n-1)(n-2)\) e somma del polinomio | gapPoly_nonneg, sum_gapPoly |
| Cancellazione di \(A\cap L\) e identità (12) dalle equazioni delle famiglie | decisive_row_identity |
| Il flusso verso due posizioni forza \(q_w=0\) | quad_flow_zero |
| Caso \(\beta=1\), dal bersaglio singolo al conflitto di Gram | singleton_weight_two, shared_double_contradiction, beta_one_from_rows |
| Espansione del secondo momento in entrate di Gram | sum_square_column_sum |
| Momenti 30 e 54 dalle tre colonne quad | quad_column_moments |
| Eliminazione delle quattro posizioni nulle e trasporto del flusso | beta_zero_from_columns |
| Ricavo dei gradi e del Gram dall'identità entrywise del quoziente | beta_zero_from_master |
| Contraddizione intera sugli insiemi \(\Omega,U,F\) | terminal_contradiction |

Il teorema beta_zero_from_master usa simmetria di \(D\), identità
entrywise del quoziente, tre etichette identiche di cardinalità 4 e
il loro sottoblocco nullo. **Non assume i momenti 30/54:** li ricava
da questi dati. Il complemento delle quattro posizioni nulle viene
costruito in un tipo di cardinalità 27. La conclusione usa insiemi
finiti effettivi di cardinalità 23,2,5 e Cauchy–Schwarz sul bersaglio
di cardinalità due.

Restano esterni:

1. La trascrizione del profilo completo del corpus in una matrice di
   incidenza e il ricavo delle somme sulle famiglie.
2. La rigidità iniziale della riga \(T\), i pesi \(2,2,1,1\) su \(R\),
   l'annullamento su \(Q,Z\) e la costruzione di \(L\).
3. Le cardinalità di \(A\cap L,U,F_0\), la dicotomia \(\beta=0,1\),
   e le disgiunzioni usate per aggiungere \(P,Z\).
4. Il collegamento di questi insiemi ai parametri dei teoremi.
   La lettera E nel teorema beta_zero_from_columns indica il supporto
   nullo di cardinalità quattro, non i due pesi doppi di \(R\).
5. Il trasporto alle celle 30 e 31 tramite permutazione delle lettere.

Sono quindi certificati entrambi i meccanismi finali di esclusione,
compreso il ricavo dei momenti dal quoziente; non è ancora certificata
l'estrazione completa dei loro dati dal profilo.

## 2. Hub P1 e saturazione

Riferimenti:
[LOGIC-T6-P1-HUB-2026-09-08.md](LOGIC-T6-P1-HUB-2026-09-08.md) e
[LOGIC-T6-P1-CLOSED-PURE-HUBS-2026-09-08.md](LOGIC-T6-P1-CLOSED-PURE-HUBS-2026-09-08.md).

Nel namespace FloodNewP1Hub:

* permutation_from_two_matchings costruisce una vera equivalenza
  \(P:H\simeq H\) da un unico vicino uscente e da un unico entrante.
* hub_phase_decomposition usa l'adiacenza effettiva su
  \(H\times\mathbb Z/3\mathbb Z\), la simmetria e l'invarianza per
  traslazione. Deriva la relazione fra le due direzioni, costruisce
  \(P\), ne prova l'assenza di punti fissi e verifica
  \(D_H=R+P+P^{\mathsf T}\). Qui \(R\) è l'adiacenza di fase zero
  e \(D_H\) è la somma delle tre fasi.
* phase_univ identifica i tre elementi delle fasi con \(0,1,-1\),
  usando cardinalità e aritmetica del campo, senza generare
  permutazioni di hub.

Nel namespace FloodNewP1:

* pure_saturation certifica la varianza nulla da cardinalità 20,
  primo momento 40 e secondo momento 80.
* pure_saturation_from_gram ricava quei momenti direttamente da
  \[
  ZZ^{\mathsf T}=12I+5J-K^2-K,\quad K\mathbf1=3\mathbf1,
  \quad Z\mathbf1=10\mathbf1,
  \]
  su quattro hub e venti colonne, e conclude che ogni colonna di
  \(Z\) ha somma 2.

Restano esterni la scelta della gauge tramite i triangoli \(hxy\) e
\(h,\ell,T_\ell\); la deduzione dei vicini unici di fase \(+1,-1\)
da \(\mu=2\); il fatto che \(R\) sia il matching sui quattro puri;
il ricavo del Gram di \(Z\) dal blocco globale; la classificazione
di \(K\), i tipi di ciclo di \(P\), i divieti locali e i trasferimenti
spettrali delle note.

## 3. Partner puri, M12 e fase della griglia

Riferimenti:
[LOGIC-T6-P1-M12-INTERLOCK-2026-09-08.md](LOGIC-T6-P1-M12-INTERLOCK-2026-09-08.md),
[LOGIC-T6-DOUBLE-TRIANGLE-GRID-2026-09-08.md](LOGIC-T6-DOUBLE-TRIANGLE-GRID-2026-09-08.md)
e [LOGIC-T6-P1-GRID-PHASE-2026-09-08.md](LOGIC-T6-P1-GRID-PHASE-2026-09-08.md).

Nel namespace FloodNewP1Pairs:

* pair_partner_degree_two usa etichette di due punti, un insieme
  finito di vertici esterni e una relazione di adiacenza. Un partner
  unico per ciascun punto, insieme al divieto di doppia intersezione
  su un arco, forza esattamente due vicini con un puro comune.
* degree_two_component_closed prova che due partner già interni
  esauriscono un insieme di partner di grado totale due.

Nel namespace FloodNewP1:

* phase_fiber_sum ricava la somma delle fasi dalle cardinalità
  effettive delle loro fibre.
* singleton_anchor_aligned prende le capacità intere
  \[
  \#\{r:t_r=\delta\}=1+[\delta=0]-[\delta=\alpha]
  \]
  e l'iniettività delle radici \(r\mapsto r-t_r\); conclude
  \(\alpha=0\) tramite somme nel campo a tre elementi.

Restano da formalizzare:

1. L'identificazione dei dodici puri con M12, la tabella delle
   distanze e molteplicità e il conteggio dei 48 vertici.
2. Il ricavo dei partner unici dalla geometria locale. Il teorema
   sui partner certifica il successivo passo combinatorio; non
   assume direttamente il grado due come premessa.
3. L'identificazione esplicita di \(U\cup V\) con un \(C_6\);
   il lemma di chiusura si applica dopo questo collegamento.
4. Il triangolo di pesi 2 che forza partizione delle etichette,
   griglia indotta, nove fibre, capacità \(m-e(N[S])\le5\) e
   incastro delle due griglie.
5. Il ricavo geometrico delle capacità di fase e delle radici
   distinte. Il risultato \(\alpha=0\) è certificato; la successiva
   forma \(t_r=d-r\) non è formalizzata qui.

## 4. Flag K33, settore r=3

Riferimenti:
[LOGIC-T6-K33-R3-FLAGS-2026-09-08.md](LOGIC-T6-K33-R3-FLAGS-2026-09-08.md)
e [LOGIC-T6-K33-R3-LOCAL-2026-09-08.md](LOGIC-T6-K33-R3-LOCAL-2026-09-08.md).
Namespace: FloodNewFlags.

| Risultato | Teoremi |
| --- | --- |
| Conteggi degli spigoli fra \(U,V,X\) | mass_symm, incidence_ledger |
| Secondo momento \(1458-2a\) da incidenze e vicini comuni | square_column_sum, second_moment_from_incidence |
| Disuguaglianze intere consecutive | consecutive_lower, sum_square_lower |
| Finestra \(48\le a\le57\) | edge_window |
| Finestra direttamente dai dati di incidenza | incidence_edge_window |
| Disuguaglianza \(d_U(u)+d_{U_C}(u)\le6\) | coupled_degree_from_capacity |
| Due punti disponibili con capacità uno | two_point_capacity |
| Saturazione del gruppo con due vicini liberi interni | saturated_group_degree |
| Bound condizionale \(a\le54\) | local_triangle_bound |

incidence_edge_window non assume il secondo momento: lo ricava
dall'identità dei vicini comuni e dalle nove righe di incidenza
di somma 6. La partizione disgiunta nei tre insiemi, il bilancio
dei gradi, la simmetria e \(3\mid a\) sono ipotesi esplicite.

local_triangle_bound non assume il grado globale al massimo 4:
lo deduce dalla disuguaglianza accoppiata nel gruppo distinto e
dalle capacità effettive su due punti per ogni altro vertice.

Restano esterni:

1. La normal form Hadamard e l'identificazione dei vertici con le
   tre copie dei flag nel modello affine.
2. Il conteggio del core che fornisce le nove righe di somma 6,
   il bilancio \(d_U=d_V\) e il grado noncore 12.
3. Il collegamento dell'identità dei vicini comuni all'equazione
   SRG globale e la divisibilità \(3\mid a\) dall'azione sugli spigoli.
4. La costruzione di \(U_A,U_B,U_C\), la foresta delle etichette,
   il limite \(\Delta(U_C)\le2\) e i tre contenitori triangolari.
5. La propagazione di un triangolo libero a tutto il gruppo,
   l'identificazione dei due vicini non liberi e il ricavo delle
   due capacità residue negli altri gruppi.
6. La composizione di questi fatti con local_triangle_bound.
   Il conteggio finale è certificato, ma manca ancora un teorema
   direttamente quantificato su una SRG contenente quel triangolo.

## 5. Profili del prisma meno uno spigolo

Riferimento:
[LOGIC-T6-PRISM-MINUS-EDGE-2026-09-08.md](LOGIC-T6-PRISM-MINUS-EDGE-2026-09-08.md).
Namespace: FloodNewPrismProfiles.

La struttura Counts contiene le molteplicità naturali di tutti i
**17 tipi ammessi**: tre singleton, nove coppie e cinque triple.
Il numero 15 nella conclusione è il numero di colonne di cardinalità
due, contate con molteplicità.

IncidenceEquations registra tutte le sei somme di riga, i nove
conteggi delle coppie superiore/inferiore, i tre conteggi delle
coppie inferiori e il totale di 27 colonne.

* full_table ricava tutte le molteplicità da queste equazioni,
  usando come parametri le molteplicità effettive di Aac, Bac, Cac.
* triple_constraints ricava i loro limiti e la somma 5.
* reversal è definita su tutte le 17 coordinate e
  reversal_involutive ne verifica l'involutività.
* two_profiles_up_to_reversal ricava i due profili della nota,
  applicando il reversal effettivo alle coordinate.
* size_counts ricava 5 singleton, 15 coppie e 7 triple senza
  scegliere un profilo.
* first_profile_incidence e second_profile_incidence verificano
  che entrambe le tabelle rispettano i conteggi di incidenza.

Non viene assunta in partenza la tabella parametrizzata, né soltanto
un'equazione su tre parametri già normalizzati.
Rimane esterno il ponte dal grafo specificato alla lista dei 17 tipi
e ai conteggi di riga/coppia. Non sono formalizzati un completamento
di \(D,Y,F\) o un'esclusione dei due profili, che la nota stessa non
dimostra.

## 6. Proiettori del quoziente e collegamento al grafo

Namespace: FloodQuotientProjectors e FloodGraphProjectors.

Per una matrice reale simmetrica B su 33 indici, con somme di riga
14 ed equazione B²+B=12I+6J, vengono definiti esplicitamente
P3=(B+4I−6J/11)/7 e Pm4=(3I−B+J/3)/7.

| Passaggio | Teoremi in FloodQuotientProjectors |
| --- | --- |
| Identità BJ=JB=14J e J²=33J | mul_J, J_mul, J_square |
| Idempotenza dei due proiettori | projector3_idempotent, projectorM4_idempotent |
| Azione di B sulle immagini | B_mul_P3, B_mul_Pm4 |
| Immagini esattamente uguali agli autospazi | range_P3_eq_eigenspace, range_Pm4_eq_eigenspace |
| Decomposizione dell'identità | projectors_sum |
| Tracce (114+2t)/7 e (110−2t)/7, da trace B=2t | trace_P3, trace_Pm4 |
| Traccia uguale al rango, ricavata dalla proiezione sulla propria immagine | trace_eq_rank_of_idempotent |
| Ranghi 24/8 e 18/14 | ranks_t27, ranks_t6 |
| Dimensioni degli autospazi 24/8 e 18/14 | eigenspace_dimensions_t27, eigenspace_dimensions_t6 |

Non vengono assunte molteplicità spettrali né un'uguaglianza tra traccia
e rango specifica di questi proiettori. Il lemma generale sugli
idempotenti è dimostrato tramite LinearMap.IsProj.trace di Mathlib.

In FloodGraphProjectors, ranks_t27 e ranks_t6 partono da un grafo
G su I×ZMod 3, da G.IsSRGWith 99 14 1 2 e da TranslationInvariant G.
Ricavano ordine 33, simmetria, somme di riga ed equazione del quoziente
mediante i teoremi di FloodCyclicGraph, poi applicano i proiettori.

**Resta esplicita la traccia del quoziente, rispettivamente 54 o 12.**
Il modulo non classifica i tipi delle orbite per dedurre trace B=2t.
Inoltre la presentazione dei vertici come I×ZMod 3 e l'invarianza per
traslazione sono le ipotesi coordinate del ponte; non viene costruita
qui tale presentazione da un automorfismo astratto di ordine tre.

## 7. Significato delle ipotesi residue

Le ipotesi strutturali elencate sopra sono parametri dei teoremi,
non assiomi aggiunti a Lean. Per ottenere gli enunciati geometrici
completi occorre dimostrarle dalla fondazione SRG, dalle orbite
e dal profilo specifico, quindi comporre i teoremi.
Questa composizione integrale non è ancora presente negli otto moduli.
