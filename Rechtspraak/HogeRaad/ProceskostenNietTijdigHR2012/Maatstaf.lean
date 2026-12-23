import Basis.Verwijzing

/-!
# HR 30 november 2012: proceskosten als pas tijdens het beroep is beslist

Bron: [ECLI:NL:HR:2012:BY4638](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:HR:2012:BY4638). Art. 8:75 Awb geeft de
rechter een bevoegdheid. De Hoge Raad legt uit wanneer hij die in beginsel moet gebruiken.
-/

namespace Rechtspraak.ProceskostenNietTijdigHR2012

/-- Rov. 3.2.2: heeft het bestuursorgaan niet tijdig beslist, is daartegen beroep ingesteld en is daarna alsnog
beslist, dan behoort de rechter het bestuursorgaan "in beginsel" te veroordelen in de kosten van dat beroep, ook als
dat verder niets oplevert. Rov. 3.2.4: feiten of omstandigheden kunnen reden zijn om af te wijken. -/
@[overweging "3.2.2", overweging "3.2.4"]
def behoortTeVeroordelen (nietTijdig beroepIngesteld daarnaBeslist redenOmAfTeWijken : Bool) : Bool :=
  nietTijdig && beroepIngesteld && daarnaBeslist && !redenOmAfTeWijken

end Rechtspraak.ProceskostenNietTijdigHR2012
