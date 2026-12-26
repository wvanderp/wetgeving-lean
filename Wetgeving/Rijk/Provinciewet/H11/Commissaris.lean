import Wetgeving.Rijk.Gemeentewet.H11.OpenbareOrde
import Wetgeving.Rijk.Provinciewet.H03.Vergadering
import Wetgeving.Rijk.Provinciewet.H10.GedeputeerdeStaten
import Wetgeving.Rijk.WetOpenOverheid.H04.Verzoek

/-!
# Provinciewet, hoofdstuk XI: de bevoegdheid van de commissaris (art. 175, 176, 179 en 182)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

De commissaris is twee dingen: orgaan van de provincie, en rijksorgaan met een ambtsinstructie van de regering (art. 182). Art. 180 staat in `H10/Geschillen.lean`. Art. 177, 178 en 181 zijn vervallen.
-/

namespace Wetgeving.Provinciewet

/-- Art. 175: ziet de commissaris hier op toe (lid 1), of bevordert hij het alleen (lid 2 en 3)? -/
@[artikel "175" 1, artikel "175" 2, artikel "175" 3]
def art175_zietToe : Gemeentewet.Zorgplicht → Bool
  | .tijdigBeleid | .samenwerking | .burgerparticipatie | .bezwaarschriften | .klachten => true
  | .integriteit | .overigeBehartiging => false

/-- Art. 176: wie de provincie in en buiten rechte vertegenwoordigt: de commissaris, of wie hij aanwijst. -/
@[artikel "176" 1, artikel "176" 2]
def art176_vertegenwoordiger {P : Type} (commissaris : P) (aangewezen : Option P) : P := aangewezen.getD commissaris

/-! ## Art. 182: de ambtsinstructie -/

/-- De taken van de ambtsinstructie (art. 182 lid 1 en 3). -/
@[artikel "182" 1, artikel "182" 3]
inductive Rijkstaak where
  /-- a: samenwerking tussen rijksambtenaren in de provincie en met de besturen. -/
  | samenwerking
  /-- b: gemeenten regelmatig bezoeken. -/
  | gemeentebezoek
  /-- c: adviseren en bemiddelen bij verstoorde verhoudingen in een gemeente, en als de bestuurlijke integriteit in het geding is. -/
  | bemiddeling
  /-- d: adviseren aan regering en ministers over andere onderwerpen dan die van art. 116. -/
  | adviesAanRegering
  /-- e: coördinatie van de voorbereiding van de civiele verdediging. -/
  | civieleVerdediging
  /-- f: bewaring en registratie van stukken. -/
  | archief
  /-- Lid 3: een andere taak; `bijWet`: de wet draagt haar op. -/
  | andere (bijWet : Bool)
  deriving DecidableEq, Repr

/-- Art. 182 lid 1 en 3: kan de commissaris als rijksorgaan met deze taak zijn belast? Andere taken alleen bij de wet. -/
@[artikel "182" 1, artikel "182" 3]
def Rijkstaak.mag : Rijkstaak → Bool
  | .andere bijWet => bijWet
  | _ => true

/-- Art. 182 lid 2: mag de commissaris alle vergaderingen van een gemeentebestuur bijwonen, en alle stukken inzien die hij nodig heeft? Alleen voor de taak van onderdeel c. -/
@[artikel "182" 2]
def Rijkstaak.magMeekijken (t : Rijkstaak) (nodigVolgensCommissaris : Bool) : Bool := t == .bemiddeling && nodigVolgensCommissaris

/-- **Bij een integriteitskwestie kan de commissaris ook aanschuiven bij de besloten vergadering van het college.** Voor een gewoon gemeentebezoek kan hij dat niet eisen. -/
theorem rijkstaak_meekijken (t : Rijkstaak) (n b : Bool) : (t.magMeekijken n = true ↔ t = .bemiddeling ∧ n = true) ∧ Gemeentewet.art54_besloten false = true ∧ Rijkstaak.gemeentebezoek.magMeekijken true = false ∧
    (Rijkstaak.andere b).mag = b ∧ Rijkstaak.archief.mag = true := by cases t <;> cases n <;> simp [Rijkstaak.magMeekijken, Rijkstaak.mag, Gemeentewet.art54_besloten]

/-- De ambtsinstructie als regeling (art. 182 lid 4 en 5). -/
@[artikel "182" 4, artikel "182" 5]
structure Ambtsinstructie where
  /-- Lid 4: vastgesteld bij algemene maatregel van bestuur. -/
  bijAmvb : Bool
  /-- Lid 4: de voordracht is door of mede door de minister van BZK gedaan. -/
  voordrachtMedeDoorBzk : Bool
  /-- Lid 5: de uitgifte van het Staatsblad. -/
  uitgifte : Datum
  inwerking : Datum
  /-- Lid 5: beide kamers kregen onverwijld bericht. -/
  kamersIngelicht : Bool
  deriving DecidableEq, Repr

/-- Art. 182 lid 4 en 5: is de instructie goed tot stand gekomen? Zij treedt niet eerder in werking dan twee maanden na de uitgifte. -/
@[artikel "182" 4, artikel "182" 5]
def Ambtsinstructie.inOrde (a : Ambtsinstructie) : Bool := a.bijAmvb && a.voordrachtMedeDoorBzk && a.kamersIngelicht && decide ((a.uitgifte.plusMaanden 2).nr ≤ a.inwerking.nr)

/-- Elke eis telt; een dag te vroeg is te vroeg. -/
theorem ambtsinstructie_elkeEis (a v k : Bool) : (Ambtsinstructie.mk a v ⟨2026, 11, 1⟩ ⟨2027, 1, 1⟩ k).inOrde = (a && v && k) ∧ (Ambtsinstructie.mk true true ⟨2026, 11, 2⟩ ⟨2027, 1, 1⟩ true).inOrde = false := by
  cases a <;> cases v <;> cases k <;> decide +kernel

/-- Aan wie de commissaris over een taak verantwoording aflegt of rapporteert. -/
@[artikel "179" 1, artikel "182" 6]
inductive Verantwoording where
  | provincialeStaten | minister
  deriving DecidableEq, Repr

/-- Art. 179 lid 1 en 182 lid 6: over zijn provinciale bestuur aan provinciale staten; over de ambtsinstructie rapporteert hij aan de minister, want art. 79 en 179 gelden dan niet. -/
@[artikel "179" 1, artikel "182" 6]
def verantwoordingAan (rijkstaak : Option Rijkstaak) : Verantwoording := if rijkstaak.isSome then .minister else .provincialeStaten

/-- Art. 179 lid 3 en 182 lid 6: moet de commissaris een vraag van een statenlid beantwoorden? Over zijn rijkstaken niet. -/
@[artikel "179" 3, artikel "182" 6]
def commissarisMoetAntwoorden (rijkstaak : Option Rijkstaak) (strijdMetOpenbaarBelang : Bool) : Bool := rijkstaak.isNone && moetVerstrekken strijdMetOpenbaarBelang .doorLeden

/-- **Bemiddelt de commissaris in een gemeente, dan kunnen provinciale staten hem daar niets over vragen.** Hij rapporteert alleen aan de minister. -/
theorem commissaris_rijkstaak (t : Rijkstaak) (s : Bool) : commissarisMoetAntwoorden (some t) s = false ∧ commissarisMoetAntwoorden none s = !s ∧ verantwoordingAan (some t) = .minister ∧ verantwoordingAan none = .provincialeStaten := by cases s <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 182 lid 7: wie een verzoek om een rapportage op grond van art. 4.1 Wet open overheid behandelt. -/
@[artikel "182" 7]
def rapportageverzoekNaar (v : WetOpenOverheid.Verzoek) (vraagtRapportageLid6 : Bool) : Option Verantwoording := if v.inOrde then some (if vraagtRapportageLid6 then .minister else .provincialeStaten) else none

/-- **Wie bij de provincie een rapport van de commissaris over een gemeente opvraagt, krijgt antwoord van de minister.** -/
theorem rapportage_minister : rapportageverzoekNaar { onderwerpVermeld := true } true = some .minister ∧ rapportageverzoekNaar { onderwerpVermeld := true } false = some .provincialeStaten ∧
    rapportageverzoekNaar { onderwerpVermeld := false } true = none := by decide

end Wetgeving.Provinciewet
