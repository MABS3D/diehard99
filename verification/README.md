# Verifica archiviata

`summary.txt` e `source-sha256.json` sono copie dell'esito prodotto dal
runner sul progetto originale. Prima dell'esportazione sono stati
ricontrollati i digest di tutte le 25 sorgenti elencate: coincidono con
le copie in `lean/`. I 37 moduli storici non fanno parte di quell'audit.

Le nuove esecuzioni del runner scrivono in
`work/lean-formalization/logs/`, senza sovrascrivere questa registrazione.
I file generati, le cache, gli oggetti compilati e i log intermedi non
sono inclusi nel repository.

Sono inclusi i rapporti storici `agent-reports/nearstar-spectral.md`,
`agent-reports/nearstar-integrality.md` e i dati `t6_cells.json`, citati
dalle note. Sono materiale di contesto e non dipendenze del runner.

Il PDF storico `t27-structure-2026-08-01.pdf`, richiamato come provenienza
dalla nota su `t = 27`, resta fuori da questa esportazione. La nota
identifica esplicitamente questa esclusione senza un collegamento locale
inesistente. Il registro di copertura documenta separatamente i
collegamenti matematici ancora non formalizzati.
