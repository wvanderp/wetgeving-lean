import Wetgeving.Rijk.Gemeentewet.H12.Informatie
import Wetgeving.Rijk.Provinciewet.H13.Jaarrekening

/-!
# Provinciewet, hoofdstuk XII: inrichting, informatie voor derden en opgelegde uitgaven (art. 190 en 191)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>
-/

namespace Wetgeving.Provinciewet

/-- Art. 190 lid 1–3: wat bij of krachtens AMvB (het Besluit begroting en verantwoording provincies en gemeenten) wordt geregeld. Lid 2 zegt hier "worden tevens regels gesteld": verplicht, waar art. 186 lid 2 Gemeentewet "kunnen" zegt. -/
@[artikel "190" 1, artikel "190" 2, artikel "190" 3]
def art190_grondslag : Gemeentewet.Art186_Regel → Grondwet.Opdracht
  | .inrichting | .uitvoeringsdocumenten | .informatieVoorDerden => ⟨.bijOfKrachtens, true⟩
  | .periodiek => ⟨.bijOfKrachtens, false⟩

/-- **Voor provincies moeten er regels zijn over de informatie voor derden, voor gemeenten mogen ze er zijn**, terwijl één besluit beide regelt. -/
theorem art190_naastGemeentewet (r : Gemeentewet.Art186_Regel) : (art190_grondslag r).nageleefd none = (r == .periodiek) ∧ (r.grondslag ≠ art190_grondslag r ↔ r = .uitvoeringsdocumenten ∨ r = .informatieVoorDerden) := by cases r <;> decide

/-- Art. 190 lid 6: het gemotiveerde verzoek om uitstel is op tijd, uiterlijk twee weken voor het einde van de termijn, en noemt tot wanneer: "tot uiterlijk een in dat verzoek te noemen datum". -/
@[artikel "190" 6]
def uitstelverzoekTijdig (i : Gemeentewet.InformatieVoorDerden) (noemtDatum : Bool) : Bool := i.uitstelGevraagd.any (fun d => decide (d + weken 2 ≤ i.termijn)) && noemtDatum

/-- Art. 190 lid 4–7: schieten gedeputeerde staten tekort, zodat de minister een mededeling en een aanwijzing geeft? De informatie is te laat of van onvoldoende kwaliteit. Lid 4: de termijn is die voor de begroting of de jaarrekening. -/
@[artikel "190" 4, artikel "190" 5, artikel "190" 7]
def informatieTekort (i : Gemeentewet.InformatieVoorDerden) (noemtDatum : Bool) (dag : Dag) : Bool :=
  let laatste := if uitstelverzoekTijdig i noemtDatum then i.uitstelTot.getD i.termijn else i.termijn
  match i.ontvangen with
  | none => decide (laatste < dag)
  | some ontvangen => !i.kwaliteitVoldoende || decide (laatste < ontvangen)

vereist FinancieleVerhoudingswet art "17a" lid 4 voor informatieTekort omdat "de informatie voor specifieke uitkeringen"

/-- Een verzoek zonder datum levert niets op; bij een gemeente hoeft die er niet in te staan. Slechte cijfers op tijd zijn ook een tekort. -/
theorem uitstel_datum : let i : Gemeentewet.InformatieVoorDerden := { termijn := 100, uitstelGevraagd := some 86, uitstelTot := some 120, ontvangen := some 110 }
    informatieTekort i true 130 = false ∧ informatieTekort i false 130 = true ∧ i.tekort 130 = false ∧ informatieTekort { i with uitstelGevraagd := some 87 } true 130 = true ∧
    informatieTekort { termijn := 100, ontvangen := some 90, kwaliteitVoldoende := false } true 130 = true ∧ informatieTekort { termijn := 100 } true 100 = false ∧ informatieTekort { termijn := 100 } true 101 = true := by decide

/-- Art. 190 lid 7: na een aanwijzing hebben gedeputeerde staten tien werkdagen. -/
@[artikel "190" 7]
def art190_lid7_uiterlijk (aanwijzing : Dag) : Dag := Gemeentewet.werkdagLater 10 aanwijzing

/-- Art. 190 lid 8: volgen zij de aanwijzing niet op, dan kunnen de ministers van BZK en Financiën de betalingen uit het provinciefonds geheel of deels opschorten, hoogstens zesentwintig weken. -/
@[artikel "190" 8]
def art190_lid8_opschorting (aanwijzingOpgevolgd beideMinisters : Bool) (aantalWeken : Nat) : Bool := decide (aantalWeken ≤ 26) && beideMinisters && !aanwijzingOpgevolgd

vereist FinancieleVerhoudingswet art "15" lid 1 voor art190_lid8_opschorting omdat "de betalingen uit het provinciefonds"
vereist FinancieleVerhoudingswet art "17b" voor art190_lid8_opschorting omdat "hoe de opschorting eindigt"

/-- Art. 191: uitgaven opleggen aan provincies kan alleen bij of krachtens de wet. -/
@[artikel "191"]
def art191_magOpleggen (grondslag : Option Grondwet.Grondslag) : Bool := grondslag.any (Grondwet.Wetsterm.bijOfKrachtens.toegestaan ·)

/-- Wat zo wordt opgelegd, is een verplichte uitgave (art. 197 onder b), die de minister zelf op de begroting kan zetten. Zonder wettelijke grondslag kan niemand het opleggen. -/
theorem art191_verplicht (w : Bool) : art191_magOpleggen none = false ∧ art191_magOpleggen (some .geen) = false ∧ art191_magOpleggen (some .krachtensWet) = true ∧ art198_ministerBegroot .opgelegd false w = w := by cases w <;> decide

end Wetgeving.Provinciewet
