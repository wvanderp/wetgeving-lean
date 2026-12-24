import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Klachten
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.HogeRaad

/-!
# Wet op de rechterlijke organisatie, hoofdstuk 3 (art. 111–123): de procureur-generaal bij de Hoge Raad

Het maximale aantal leden (art. 113) staat in `H02/HogeRaad.lean`, de klachten (art. 120 lid 3 en 4) in `H02/Klachten.lean`.

Bron: BWBR0001830, toestand 2023-07-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-- De taken van de procureur-generaal bij de Hoge Raad (art. 111 lid 2–4, 121 en 122). -/
@[artikel "111" 2, artikel "111" 3, artikel "111" 4, artikel "121"]
inductive ParketHRTaak where
  /-- Lid 2 onder a: Kamerleden, ministers en staatssecretarissen vervolgen voor ambtsmisdrijven. -/
  | vervolgingAmbtsmisdrijven
  /-- Onder b: conclusies nemen. -/
  | conclusie
  /-- Onder c: cassatie in het belang der wet. -/
  | cassatieBelangDerWet
  /-- Onder d: vorderingen over rechters (hoofdstuk 6A Wet rechtspositie rechterlijke ambtenaren). -/
  | vorderingOverRechter
  /-- Lid 3: het werk van het openbaar ministerie als de Hoge Raad ten principale recht doet. -/
  | openbaarMinisterieTenPrincipale
  /-- Art. 121: waken voor de handhaving van de wet door de gerechten. -/
  | toezichtGerechten
  /-- Lid 4: een andere taak uit een wet. -/
  | anders
  deriving DecidableEq, Repr

vereist WetRechtspositieRechterlijkeAmbtenaren art "46o" voor ParketHRTaak omdat "hoofdstuk 6A: vorderingen over rechters"

/-- **De procureur-generaal bij de Hoge Raad hoort niet bij het openbaar ministerie.** Art. 125 noemt hem niet; alleen in twee gevallen doet hij zijn werk. -/
@[artikel "111" 2, artikel "111" 3]
def ParketHRTaak.isWerkVanOM : ParketHRTaak → Bool
  | .vervolgingAmbtsmisdrijven | .openbaarMinisterieTenPrincipale => true
  | _ => false

/-- Art. 111 lid 1 en 5 en 116: de procureur-generaal leidt het parket; zijn plaatsvervanger en de advocaten-generaal kunnen zijn bevoegdheden
mede uitoefenen, tenzij de aard zich verzet. Advocaten-generaal in buitengewone dienst en plaatsvervangende advocaten-generaal doen dat alleen voor conclusies
en alleen na een oproep (art. 113 lid 2 en 119 lid 3). -/
@[artikel "111" 1, artikel "111" 5, artikel "113" 2, artikel "116", artikel "119" 3]
def magUitoefenen (a : Ambt) (t : ParketHRTaak) (aardVerzetZich opgeroepen : Bool) : Bool :=
  match a with
  | .procureurGeneraalHR => true
  | .plvProcureurGeneraalHR | .advocaatGeneraalHR => !aardVerzetZich
  | .advocaatGeneraalBuitengewoneDienstHR => opgeroepen && !aardVerzetZich && (t == .conclusie || t == .openbaarMinisterieTenPrincipale)
  | _ => false

/-- Buiten het parket bij de Hoge Raad heeft niemand deze bevoegdheden, ook het College van procureurs-generaal niet. -/
theorem uitoefenen_alleenParketHR (a : Ambt) (t : ParketHRTaak) (v o : Bool) (h : magUitoefenen a t v o = true) : a.onderdeel = 4 := by
  cases a <;> first | rfl | (simp [magUitoefenen] at h)

/-- Een lid van het parket, voor de vervanging (art. 117). -/
@[artikel "117"]
structure Parketlid where
  ambt : Ambt
  /-- Hoger is ouder in rang. -/
  ancienniteit : Nat
  beschikbaar : Bool
  deriving DecidableEq, Repr

/-- De oudste in rang van een lijst. -/
def oudsteInRang (l : List Parketlid) : Option Parketlid :=
  l.foldl (fun b x => match b with
    | none => some x
    | some y => if y.ancienniteit < x.ancienniteit then some x else some y) none

/-- Art. 117: wie vervangt de procureur-generaal? Eerst de plaatsvervanger, dan de advocaat-generaal oudste in rang. -/
@[artikel "117"]
def vervangerPG (l : List Parketlid) : Option Parketlid :=
  let er := l.filter (·.beschikbaar)
  er.find? (·.ambt == .plvProcureurGeneraalHR) <|> oudsteInRang (er.filter (·.ambt == .advocaatGeneraalHR))

example : vervangerPG [⟨.plvProcureurGeneraalHR, 9, false⟩, ⟨.advocaatGeneraalHR, 3, true⟩, ⟨.advocaatGeneraalHR, 7, true⟩] =
    some ⟨.advocaatGeneraalHR, 7, true⟩ := by decide

/-- Wie bij het parket invalt (art. 118 en 119). -/
@[artikel "118", artikel "119" 1, artikel "119" 2, artikel "119" 4]
inductive Waarneming where
  /-- Art. 118: door de minister, als procureur-generaal. -/
  | procureurGeneraal
  /-- Art. 119 lid 1 en 2: door de minister, op aanbeveling van de procureur-generaal, als plaatsvervangend advocaat-generaal voor een termijn. -/
  | plvAdvocaatGeneraal
  /-- Art. 119 lid 4: door de president van de Hoge Raad, op aanbeveling van de procureur-generaal, als advocaat-generaal. -/
  | raadsheerAlsAdvocaatGeneraal
  deriving DecidableEq, Repr

/-- De omstandigheden van een waarneming. -/
@[artikel "119" 1, artikel "119" 2, artikel "119" 4]
structure Waarnemingsbesluit where
  soort : Waarneming
  ambt : Ambt
  aanbevelingPG : Bool
  /-- Hij stemt ermee in. -/
  instemming : Bool
  termijnBepaald : Bool
  deriving DecidableEq, Repr

/-- Art. 118 en 119: kan hij worden belast? Een officier heeft bij aanwijzing niets te kiezen, een rechter wel. Voor lid 1 telt een ambt van art. 2 lid 1–3 Wet
rechtspositie rechterlijke ambtenaren; hier gelezen als elk ambt bij rechtbank, hof of openbaar ministerie. -/
@[artikel "118", artikel "119" 1, artikel "119" 2, artikel "119" 4]
def Waarnemingsbesluit.geldig (w : Waarnemingsbesluit) : Bool :=
  match w.soort with
  | .procureurGeneraal => w.ambt == .plvProcureurGeneraalHR || w.ambt == .advocaatGeneraalHR
  | .plvAdvocaatGeneraal => w.aanbevelingPG && w.termijnBepaald &&
      (w.ambt.onderdeel == 6 || w.ambt.onderdeel == 7 || ((w.ambt.onderdeel == 2 || w.ambt.onderdeel == 3) && w.instemming))
  | .raadsheerAlsAdvocaatGeneraal => w.aanbevelingPG && w.instemming &&
      (w.ambt == .vicePresidentHR || w.ambt == .raadsheerHR || w.ambt == .raadsheerBuitengewoneDienstHR)

vereist WetRechtspositieRechterlijkeAmbtenaren art "46c" voor Waarnemingsbesluit.geldig omdat "art. 119 lid 1: disciplinaire maatregelen gelden ook voor hem"

/-- **Een rechter wordt nooit tegen zijn wil lid van het parket.** -/
theorem rechter_metInstemming (w : Waarnemingsbesluit) (h : w.geldig = true) (r : w.ambt.metRechtspraakBelast = true) : w.instemming = true := by
  rcases w with ⟨s, a, p, i, t⟩
  cases i
  · cases s <;> cases a <;> simp_all [Waarnemingsbesluit.geldig, Ambt.metRechtspraakBelast, Ambt.onderdeel]
  · rfl

/-- De president van de Hoge Raad kan niet zelf als advocaat-generaal invallen. -/
theorem president_geenAG (p i t : Bool) : Waarnemingsbesluit.geldig ⟨.raadsheerAlsAdvocaatGeneraal, .presidentHR, p, i, t⟩ = false := by
  cases p <;> cases i <;> rfl

/-- Art. 121: op welke gerechten de procureur-generaal toeziet: alle drie de soorten. -/
@[artikel "121"]
def art121_toezicht (_ : Gerecht) : Bool := true

/-- Wat de procureur-generaal bij de Hoge Raad met het openbaar ministerie kan (art. 122, 123 en 143). -/
@[artikel "122" 1, artikel "122" 2, artikel "123", artikel "143"]
inductive ToezichtOpOM where
  /-- Art. 122 lid 1: de minister inlichten dat het openbaar ministerie de wet niet goed handhaaft. -/
  | ministerInlichten
  /-- Art. 122 lid 2 en 143: inlichtingen en stukken krijgen. -/
  | inlichtingenKrijgen
  /-- Art. 123: bijstand krijgen voor zijn eigen taken. -/
  | bijstandKrijgen
  /-- Zelf ingrijpen. -/
  | aanwijzingGeven
  deriving DecidableEq, Repr

/-- **Hij is toezichthouder zonder bevelen**: hij krijgt alle informatie, maar alleen de minister kan daarna een aanwijzing geven (art. 127). -/
@[artikel "122" 1, artikel "122" 2, artikel "123", artikel "143"]
def ToezichtOpOM.kan : ToezichtOpOM → Bool
  | .aanwijzingGeven => false
  | _ => true

end Wetgeving.WetOpDeRechterlijkeOrganisatie
