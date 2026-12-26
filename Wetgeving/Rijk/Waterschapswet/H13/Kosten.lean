import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Dwangbevel
import Wetgeving.Rijk.Grondwet.H05.Wetgeving
import Wetgeving.Rijk.Waterschapswet.H08.Secretaris

/-!
# Waterschapswet, hoofdstuk XIII: wie de kosten draagt, en informatie (art. 98 en 98a)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>
-/

namespace Wetgeving.Waterschapswet

/-- Een taak met haar kosten, zoals art. 98 lid 1 onderscheidt. -/
@[artikel "98" 1]
structure Taakkosten where
  /-- Het reglement draagt de taak op. -/
  inReglement : Bool
  /-- De taak gaat redelijkerwijs het belang van het gebied te boven (oordeel). -/
  bovenEigenGebied : Bool
  /-- Zij dient tevens in belangrijke mate een nationaal, of een provinciaal belang (oordeel). -/
  nationaalBelang : Bool
  provinciaalBelang : Bool
  deriving DecidableEq, Repr

/-- Wie meebetaalt (art. 98 lid 1). -/
@[artikel "98" 1]
inductive Betaler where
  | waterschap | rijk | provincie
  deriving DecidableEq, Repr

/-- Art. 98 lid 1: wie de kosten draagt: het waterschap, met bijdragen van Rijk of provincie als de taak hun belang in belangrijke mate dient. -/
@[artikel "98" 1]
def Taakkosten.betalers (t : Taakkosten) : List Betaler :=
  if !t.inReglement then [] else [.waterschap] ++ (if t.bovenEigenGebied && t.nationaalBelang then [.rijk] else []) ++ if t.bovenEigenGebied && t.provinciaalBelang then [.provincie] else []

/-- **Beschermt een dijk half Nederland, dan betaalt het Rijk mee.** Gaat het belang niet boven het gebied uit, dan betaalt het waterschap alles. -/
theorem taakkosten_betalers (n p : Bool) : (Taakkosten.mk true false n p).betalers = [.waterschap] ∧ (Taakkosten.mk true true true false).betalers = [.waterschap, .rijk] ∧ (Taakkosten.mk true true false true).betalers = [.waterschap, .provincie] ∧
    (Taakkosten.mk false true n p).betalers = [] ∧ (Taakkosten.mk true true true true).betalers.length = 3 := by cases n <;> cases p <;> decide

/-- Wie iets doet bij de vergoeding voor de waterschapsverkiezing (art. 98 lid 2). -/
@[artikel "98" 2]
inductive Verkiezingsrol where
  /-- De Minister van Infrastructuur en Waterstaat stelt haar vast. -/
  | vaststellen
  /-- De waterschappen zijn haar verschuldigd voor de kosten van gemeenten. -/
  | betalen
  /-- De Minister van Binnenlandse Zaken en Koninkrijksrelaties ontvangt haar en kan een dwangbevel geven. -/
  | ontvangen
  deriving DecidableEq, Repr

@[inherit_doc Verkiezingsrol, artikel "98" 2]
def Verkiezingsrol.wie : Verkiezingsrol → String
  | .vaststellen => "minister van IenW"
  | .betalen => "waterschappen"
  | .ontvangen => "minister van BZK"

/-- Art. 98 lid 2 met art. 4:115 en 4:117 Awb: mag de minister op deze dag een dwangbevel geven? -/
@[artikel "98" 2]
def art98_dwangbevel (eindeAanmaning : Option Dag) (betaald : Option Dag) (dag : Dag) : Bool := eindeAanmaning.any fun e => decide (e < dag) && !betaald.any (· ≤ e)

/-- **Een waterschap betaalt zijn verkiezing aan een minister, niet aan de gemeenten die haar organiseren.** De ene minister bepaalt het bedrag, de andere int het; een dwangbevel kan pas na een aanmaning. -/
theorem verkiezingskosten (d : Dag) : [Verkiezingsrol.vaststellen, .betalen, .ontvangen].map (·.wie) = ["minister van IenW", "waterschappen", "minister van BZK"] ∧ art98_dwangbevel none none d = false ∧ art98_dwangbevel (some d) none d = false ∧ art98_dwangbevel (some d) none (d + 1) = true ∧
    art98_dwangbevel (some d) (some d) (d + 1) = false := by
  refine ⟨by decide, rfl, ?_, ?_, ?_⟩ <;> simp [art98_dwangbevel]

/-- Waarover regels worden gegeven (art. 98a lid 1 en 2). -/
@[artikel "98a" 1, artikel "98a" 2]
inductive Art98a_Regel where
  /-- Lid 1: de inrichting van begroting, wijzigingen, meerjarenraming, jaarrekening en jaarverslag. -/
  | inrichting
  /-- Lid 2 onder a. -/
  | uitvoeringsdocumenten
  /-- Lid 2 onder b. -/
  | informatieVoorDerden
  deriving DecidableEq, Repr

/-- Art. 98a lid 1 en 2: de grondslag: bij of krachtens AMvB; alleen de inrichting moet worden geregeld. -/
@[artikel "98a" 1, artikel "98a" 2]
def Art98a_Regel.grondslag (r : Art98a_Regel) : Grondwet.Opdracht := ⟨.bijOfKrachtens, r == .inrichting⟩

/-- Informatie voor derden die niet deugt (art. 98a lid 3 en 4). -/
@[artikel "98a" 3, artikel "98a" 4]
structure InformatieVoorDerden where
  /-- Lid 3: tijdig verstrekt en van voldoende kwaliteit. -/
  tijdig : Bool
  voldoendeKwaliteit : Bool
  /-- Lid 3 en 4: na een aanwijzing van gedeputeerde staten alsnog in orde gebracht. -/
  aanwijzingOpgevolgd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 98a lid 3: geven gedeputeerde staten een aanwijzing? -/
@[artikel "98a" 3]
def InformatieVoorDerden.aanwijzing (i : InformatieVoorDerden) : Bool := !(i.tijdig && i.voldoendeKwaliteit)

/-- Art. 98a lid 4: zorgen gedeputeerde staten zelf voor de informatie, op kosten van het waterschap? -/
@[artikel "98a" 4]
def InformatieVoorDerden.opKostenVanWaterschap (i : InformatieVoorDerden) : Bool := i.aanwijzing && !i.aanwijzingOpgevolgd

/-- **Levert een waterschap het CBS slechte cijfers, dan maakt de provincie ze en krijgt het waterschap de rekening.** Uitkeringen opschorten, zoals bij gemeenten, kan niet: een waterschap krijgt geen geld uit een fonds. -/
theorem informatie_provincie (t k o : Bool) (r : Art98a_Regel) : (InformatieVoorDerden.mk t k o).opKostenVanWaterschap = (!(t && k) && !o) ∧ (r.grondslag.nageleefd none = false ↔ r = .inrichting) ∧ r.grondslag.nageleefd (some .krachtensWet) = true := by
  refine ⟨rfl, ?_, ?_⟩ <;> cases r <;> decide

end Wetgeving.Waterschapswet
