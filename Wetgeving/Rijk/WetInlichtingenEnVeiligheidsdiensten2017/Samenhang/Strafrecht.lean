import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H08.Geheimhouding
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H10.Slot
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Verval
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbareOrde
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.PersoonEnVrijheid
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Staat

/-!
# De Wiv 2017 en het Wetboek van Strafrecht (art. 135 en 143)
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

open Wetgeving.WetboekVanStrafrecht

/-! ## Niet meewerken (art. 143) -/

/-- Art. 143 lid 2: met opzet een misdrijf, anders een overtreding. -/
@[artikel "143" 2]
def art143_soort (opzettelijk : Bool) : Feitsoort := if opzettelijk then .misdrijf else .overtreding

/-- Art. 143 lid 3: twee jaar gevangenisstraf of zes maanden hechtenis, of een geldboete van de vierde categorie. -/
@[artikel "143" 3]
def art143_straf : Feitsoort → Strafbedreiging
  | .misdrijf => gevangenisOfBoete (jaar 2) .vierde
  | .overtreding => hechtenisOfBoete (.maanden 6) .vierde

/-- **Wie weigert te helpen tappen, riskeert evenveel als wie zelf onrechtmatig tapt** (art. 139c Sr). -/
theorem art143_alsAftappen : art143_straf (art143_soort true) = art139c.straf := by decide

/-- De verjaring van een geweigerde medewerking (art. 70 Sr): zes jaar bij opzet, anders drie. De boete is in beide gevallen
even hoog. -/
theorem art143_verjaring (opzet : Bool) (a : Artikelnr) :
    let soort := art143_soort opzet
    let feit : Verjaringsfeit := { artikel := a, soort := soort, maxima := (art143_straf soort).maxima soort }
    feit.termijn = (if opzet then some 6 else some 3) ∧
      ((art143_straf .misdrijf).maxima .misdrijf).geldboete = ((art143_straf .overtreding).maxima .overtreding).geldboete := by
  refine ⟨?_, by decide⟩
  cases opzet
  · rfl
  · simp only [art143_soort, Verjaringsfeit.termijn, Verjaringsfeit.termijnVolwassene, Verjaringsfeit.zedenZonderVerjaring, ite_true,
      Bool.false_and]
    decide

/-! ## Aftappen door een dienst -/

/-- Een inzet als rechtvaardiging voor het aftappen van art. 139c Sr: alleen wat ter uitvoering van de Wiv gebeurt. We lezen:
wat volgens de Wiv mag. -/
@[artikel "47" 1]
def aftapgrond (i : Inzet) (x : Dossier) (dag : Dag) : Aftapgrond :=
  if i.toegestaan x dag then .netwerkStrafvorderingOfInlichtingen else .geen

/-- **Een tap zonder geldige toestemming is niet alleen onrechtmatig, maar valt weer onder het strafrecht.** Met een geldige
toestemming is dezelfde tap niet strafbaar. -/
theorem tap_strafbaarZonderToestemming (i : Inzet) (x : Dossier) (dag : Dag) :
    art139c_vervuld true true true (aftapgrond i x dag) = !i.toegestaan x dag := by
  unfold aftapgrond; cases i.toegestaan x dag <;> decide

/-- Een onrechtmatig bevonden tap die doorloopt, valt dus onder art. 139c Sr. -/
theorem tap_naOnrechtmatigOordeel (i : Inzet) (x : Dossier) (dag : Dag) (h : i.bevoegdheid.getoetst = true) (ht
    : x.toets = .onrechtmatig) :
    art139c_vervuld true true true (aftapgrond i x dag) = true := by
      rw [tap_strafbaarZonderToestemming, art32_bindend i x dag h ht]; rfl

/-! ## Geheimen verklappen (art. 135) -/

/-- Art. 135 met 272 Sr: overtreedt wie opzettelijk iets vertelt het beroepsgeheim van art. 272? De plicht volgt uit art. 135. -/
@[artikel "135" 1]
def verklapt (g : Geheimhouder) (betrokken : Minister) (t : Toehoorder) : Bool :=
  art272_vervuld true (g.plicht false && !g.magSpreken betrokken t) (g.kentVertrouwelijkKarakter ||
    g.redelijkerwijsMoetenVermoeden) true

/-- Art. 135 lid 2: is voor vervolging een klacht nodig? Anders dan art. 272 lid 2 Sr nooit. -/
@[artikel "135" 2]
def art135_lid2_klachtNodig (tegenBepaaldPersoon strijdMetArt135 : Bool) : Bool :=
  art272_lid2_klachtNodig tegenBepaaldPersoon && !strijdMetArt135

/-- **Een agent die zijn mond voorbijpraat, kan altijd worden vervolgd**, ook als niemand aangifte doet. Bij een ander
beroepsgeheim is een klacht van het slachtoffer nodig. -/
theorem art135_ambtshalve : art135_lid2_klachtNodig true true = false ∧ art135_lid2_klachtNodig true false = true := by decide

/-- Een journalist inlichten is strafbaar, de commissie van toezicht inlichten nooit. -/
theorem verklapt_toezicht (g : Geheimhouder) (d : Dienst) (h : g.plicht false = true) :
    verklapt g d.minister (.ander false) = true ∧ verklapt g d.minister .commissieVanToezicht = false := by
  obtain ⟨a, b, c, e⟩ := g
  cases d <;> cases a <;> cases b <;> cases c <;> cases e <;> revert h <;> decide

/-- Is het verklapte ook een staatsgeheim, dan geldt daarnaast art. 98 Sr ("onverminderd", art. 135 lid 1). -/
@[artikel "135" 1]
def verklaptStaatsgeheim (g : Geheimhouder) (betrokken : Minister) (t : Toehoorder) (s : Staatsgeheim) : Option Strafbepaling :=
  art98_toepasselijk s true (g.plicht false && !g.magSpreken betrokken t)
    (g.kentVertrouwelijkKarakter || g.redelijkerwijsMoetenVermoeden)

/-- **Bij een staatsgeheim is de straf acht keer zo hoog.** Op het schenden van de geheimhouding staat een jaar, op het
verstrekken van een staatsgeheim acht jaar. Tegenover de commissie van toezicht valt ook dit weg. -/
theorem verklapt_staatsgeheim (g : Geheimhouder) (d : Dienst) (h : g.plicht false = true) (s : Staatsgeheim) :
    ((verklaptStaatsgeheim g d.minister (.ander false) s).map (·.straf)) = some (gevangenisOfBoete (jaar 8) .vijfde) ∧
      art272.straf = gevangenisOfBoete (jaar 1) .vijfde ∧
      verklaptStaatsgeheim g d.minister .commissieVanToezicht s = none := by
  obtain ⟨a, b, c, e⟩ := g
  cases d <;> cases s <;> cases a <;> cases b <;> cases c <;> cases e <;> revert h <;> decide

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
