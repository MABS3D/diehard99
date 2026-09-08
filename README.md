# diehard99 — prove Lean

Formalizzazioni relative al grafo fortemente regolare di parametri
`(99, 14, 1, 2)` e ai suoi possibili automorfismi.

Progetto di **Andrea Marchello**, sviluppato con assistenza di strumenti
di intelligenza artificiale per la ricerca, la scrittura e la formalizzazione.
Per citare o riutilizzare questi file, attribuire il progetto ad Andrea
Marchello; i metadati di citazione sono in [CITATION.cff](CITATION.cff).
Repository: [MABS3D/diehard99](https://github.com/MABS3D/diehard99).

Il repository contiene **62 sorgenti Lean**: i **25 nuovi moduli** elencati
in [deductive-modules.txt](lean/deductive-modules.txt) sono stati compilati
con Lean 4.32.2 e sottoposti ad audit delle dipendenze dagli assiomi.
I **37 moduli storici non sono stati ricompilati in questa verifica**;
alcuni contengono enumerazioni e il runner qui incluso non li esegue.

**La formalizzazione è parziale.** Non esiste ancora un teorema Lean che
concluda l'esclusione di `t = 27`: restano la classificazione CGSS e altri
collegamenti elencati nel [registro di copertura](docs/LEAN-COVERAGE-2026-09-08.md).
Il caso `t = 6` rimane aperto anche nelle prove scritte.

## Riprodurre la verifica

Servono Git, Python 3 ed Elan, con `lean` e `lake` disponibili nel PATH.
Preparare un progetto Mathlib separato in una cartella nuova:

```sh
mkdir -p "$HOME/diehard99-mathlib"
cd "$HOME/diehard99-mathlib"
printf '%s\n' 'leanprover/lean4:v4.32.2' > lean-toolchain
cat > lakefile.toml <<'EOF'
name = "diehard99_mathlib"
version = "0.1.0"

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "905b95818eb32af7874a58b427f50c1711a5e96c"
EOF
lake update
lake exe cache get
```

La revisione indicata è Mathlib **v4.32.2**, usata nella verifica registrata.
Tornare alla cartella di questo repository ed eseguire:

```sh
MATHLIB_PROJECT="$HOME/diehard99-mathlib" python3 scripts/check_lean_deductive.py
```

Il runner compila soltanto i 25 moduli del manifest, risolve gli import
locali e controlla tutte le loro dichiarazioni, incluse le ausiliarie.
Accetta soltanto gli assiomi fondazionali `propext`, `Classical.choice`
e `Quot.sound`; `sorryAx` o assiomi aggiuntivi fanno fallire l'audit.
Non avvia enumeratori di configurazioni o solver esterni.

Ogni nuova esecuzione produce risultati locali in
`work/lean-formalization/logs/`. La [verifica archiviata](verification/summary.txt)
riporta 25 moduli e 516 dichiarazioni controllate, di cui 450 teoremi
incluse le ausiliarie generate da Lean. I [digest SHA-256](verification/source-sha256.json)
identificano esattamente le 25 sorgenti verificate; non sono una nuova
certificazione dei moduli storici.

## Documentazione

Il [registro di copertura](docs/LEAN-COVERAGE-2026-09-08.md) distingue
risultati formalizzati, ipotesi ancora esterne e lacune. Le note
`docs/LOGIC-*.md` e l'audit di `t = 27` conservano le argomentazioni
matematiche e il loro contesto. Sono inclusi anche i due rapporti storici
e il file di dati `t6_cells.json` richiamati dalle note; il PDF storico di
provenienza resta escluso, come indicato in
[verification/README.md](verification/README.md).
