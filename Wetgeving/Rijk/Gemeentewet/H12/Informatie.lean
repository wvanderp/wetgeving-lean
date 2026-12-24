import Wetgeving.Rijk.Gemeentewet.H13.Jaarrekening

/-!
# Gemeentewet, hoofdstuk XII: inrichting, informatie voor derden en opgelegde uitgaven (art. 186 en 187)

Bron: BWBR0005416, toestand 31 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>
-/

namespace Wetgeving.Gemeentewet

/-- Art. 186 lid 1–3: wat bij of krachtens AMvB (het Besluit begroting en verantwoording provincies en gemeenten) wordt geregeld. Alleen
de inrichting van de stukken moet daarin staan. -/
@[artikel "186" 1, artikel "186" 2, artikel "186" 3]
inductive Art186_Regel where
  /-- Lid 1: begroting, wijzigingen, meerjarenraming, jaarrekening en jaarverslag. -/
  | inrichting
  /-- Lid 2 onder a. -/
  | uitvoeringsdocumenten
  /-- Lid 2 onder b. -/
  | informatieVoorDerden
  /-- Lid 3: periodieke informatie, ook aan het CBS. -/
  | periodiek
  deriving DecidableEq, Repr

@[inherit_doc Art186_Regel, artikel "186" 1, artikel "186" 2, artikel "186" 3]
def Art186_Regel.grondslag : Art186_Regel → Grondwet.Opdracht
  | .inrichting => ⟨.bijOfKrachtens, true⟩
  | _ => ⟨.bijOfKrachtens, false⟩

/-- Informatie voor derden die naar de minister gaat (art. 186 lid 4–6). -/
@[artikel "186" 4]
structure InformatieVoorDerden where
  /-- Lid 4: de laatste dag, dezelfde als voor de begroting (art. 191 lid 2) of de jaarrekening (art. 200). -/
  termijn : Dag
  /-- Lid 6: de dag van een gemotiveerd verzoek om uitstel. -/
  uitstelGevraagd : Option Dag := none
  /-- Lid 6: het uitstel dat de minister gaf. -/
  uitstelTot : Option Dag := none
  ontvangen : Option Dag := none
  kwaliteitVoldoende : Bool := true
  deriving DecidableEq, Repr

vereist FinancieleVerhoudingswet art "17a" lid 4 voor InformatieVoorDerden omdat "de informatie voor specifieke uitkeringen"

/-- Art. 186 lid 6: het verzoek om uitstel is op tijd: uiterlijk twee weken voor het einde van de termijn. De minister beslist binnen twee
weken, dus voordat de termijn voorbij is. -/
@[artikel "186" 6]
def InformatieVoorDerden.verzoekTijdig (i : InformatieVoorDerden) : Bool := i.uitstelGevraagd.any fun d => decide (d + weken 2 ≤ i.termijn)

/-- Art. 186 lid 4–7: schiet het college tekort? Dan doet de minister mededeling (lid 5) en geeft hij een aanwijzing (lid 7). -/
@[artikel "186" 4, artikel "186" 5, artikel "186" 7]
def InformatieVoorDerden.tekort (i : InformatieVoorDerden) (dag : Dag) : Bool :=
  let laatste := if i.verzoekTijdig then i.uitstelTot.getD i.termijn else i.termijn
  match i.ontvangen with
  | some o => decide (laatste < o) || !i.kwaliteitVoldoende
  | none => decide (laatste < dag)

/-- De `n`-de werkdag na een dag. -/
def werkdagLater : Nat → Dag → Dag
  | 0, d => d
  | n + 1, d => werkdagLater n (AlgemeneTermijnenwet.verschuif (d + 1))

/-- Art. 186 lid 7: na een aanwijzing heeft het college tien werkdagen. -/
@[artikel "186" 7]
def art186_lid7_uiterlijk (aanwijzing : Dag) : Dag := werkdagLater 10 aanwijzing

/-- Een aanwijzing op maandag 25 maart 2024: Goede Vrijdag en tweede paasdag tellen niet mee, dus tot en met woensdag 10 april. -/
example : (Kalender.datumVan (art186_lid7_uiterlijk (Datum.nr ⟨2024, 3, 25⟩))) = ⟨2024, 4, 10⟩ := by decide +kernel

/-- Art. 186 lid 8: volgt het college de aanwijzing niet op, dan kunnen de ministers van BZK en Financiën de uitkering uit het gemeentefonds
geheel of deels opschorten, hoogstens zesentwintig weken. Het is uitstel van betaling, geen korting. -/
@[artikel "186" 8]
def art186_lid8_opschorting (aanwijzingOpgevolgd beideMinisters : Bool) (aantalWeken : Nat) : Bool :=
  !aanwijzingOpgevolgd && beideMinisters && decide (aantalWeken ≤ 26)

vereist FinancieleVerhoudingswet art "15" lid 1 voor art186_lid8_opschorting omdat "de betalingen uit het gemeentefonds"
vereist FinancieleVerhoudingswet art "17b" voor art186_lid8_opschorting omdat "hoe de opschorting eindigt"

/-- Art. 187: uitgaven opleggen aan gemeenten kan alleen bij of krachtens de wet. -/
@[artikel "187"]
def art187_magOpleggen (grondslag : Option Grondwet.Grondslag) : Bool :=
  grondslag.any (Grondwet.Wetsterm.bijOfKrachtens.toegestaan ·)

end Wetgeving.Gemeentewet
