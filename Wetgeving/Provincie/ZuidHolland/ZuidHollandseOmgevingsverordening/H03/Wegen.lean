import Basis.Verwijzing
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H02.Locaties

/-!
# Zuid-Hollandse Omgevingsverordening, afdeling 3.8: activiteiten rond provinciale wegen

Bron: CVDR730926 versie 5 (geldend vanaf 1 september 2026), art. 3.170–3.180. Voor APV 2:10 lid 6, 2:11 lid 3, 2:12 lid 3,
2:46 lid 2, 2:64 lid 4, 4:13 lid 3, 5:6 lid 3 en 5:20 lid 1. De APV wijkt voor
"beperkingengebiedactiviteiten met betrekking tot een weg … waarvoor regels zijn gesteld".
-/

namespace Wetgeving.ZuidHollandseOmgevingsverordening

/-- Art. 3.177 lid 1: de activiteiten van paragraaf 3.8.2. -/
@[artikel "3.177" 1]
inductive Wegactiviteit where
  /-- Onder a: de vorm, loop, constructie of het profiel van de weg veranderen. -/
  | wegVeranderen
  /-- Onder b: werken maken, behouden, veranderen of verwijderen. -/
  | werk
  /-- Onder c: vaste stoffen of voorwerpen storten, plaatsen, neerleggen of laten staan. -/
  | voorwerp
  /-- Onder d: houtgewas beplanten, behouden of vellen. -/
  | houtgewas
  /-- Onder e: een standplaats innemen voor handel of bedrijf, met daarvoor bestemde middelen. -/
  | standplaats
  /-- Een activiteit die niet in de lijst staat, zoals rijden over de berm. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 3.179 lid 1 onder a–f: licht werk. -/
@[artikel "3.179" 1]
inductive LichtWerk where
  /-- Onder a: huis-, bouw- of kastaansluiting (lengte in meters). -/
  | aansluiting (lengteM : Nat)
  | kathodischeBeschermpaal
  | glasvezelInBestaandeBuis
  | lasgatAfsluiterOfVerbindingsmof
  | sonderingProefsleufOfBoring
  | herstelTrace
  deriving DecidableEq, Repr

/-- Feiten voor art. 3.179. -/
@[artikel "3.179"]
structure Art3_179_Feiten where
  soort : LichtWerk
  /-- Ten minste 200 meter vrij zicht op de weg. -/
  zicht200m : Bool
  /-- Aanleg, wijziging of herinrichting van de weg is in voorbereiding of uitvoering. -/
  wegInVoorbereiding : Bool := false
  /-- Lid 2 onder a. -/
  openbrekenGeslotenVerharding : Bool := false
  /-- Lid 2 onder b: kabel ondieper dan 0,6 m of leiding ondieper dan 0,8 m. -/
  teOndiep : Bool := false
  /-- Lid 2 onder c: parallel aan en minder dan 1 m buiten de wegverharding. -/
  dichtLangsVerharding : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3.179: licht werk waarvoor een melding volstaat. -/
@[artikel "3.179"]
def art3_179_meldingsplicht (f : Art3_179_Feiten) : Bool :=
  f.zicht200m && !f.wegInVoorbereiding &&
    (match f.soort with | .aansluiting l => decide (l ≤ 20) | _ => true) &&
    !(f.openbrekenGeslotenVerharding || f.teOndiep || f.dichtLangsVerharding)

/-- Feiten over een activiteit bij een weg. -/
@[artikel "3.170"]
structure Art3_170_Feiten where
  ligging : Wegligging
  activiteit : Wegactiviteit
  /-- Art. 3.177 lid 2: door of in opdracht van gedeputeerde staten. -/
  doorGedeputeerdeStaten : Bool := false
  /-- Ingevuld als het om licht werk van art. 3.179 gaat. -/
  lichtWerk : Option Art3_179_Feiten := none
  deriving DecidableEq, Repr

/-- **Koppelpunt.** De verordening stelt regels voor deze beperkingengebiedactiviteit bij een weg.
De specifieke zorgplicht van art. 3.173 geldt voor *elke* beperkingengebiedactiviteit bij een
provinciale weg; het soort activiteit doet er dus niet toe. -/
@[artikel "3.170"]
def art3_170_regelsGesteld (f : Art3_170_Feiten) : Bool := art2_9_beperkingengebied f.ligging

/-- Art. 3.177: de inhoudelijke regels van paragraaf 3.8.2 gelden. Dit is de engere lezing van
"regels gesteld", waarin de zorgplicht niet meetelt. -/
@[artikel "3.177"]
def art3_177_inhoudelijkeRegels (f : Art3_170_Feiten) : Bool :=
  art2_9_beperkingengebied f.ligging && f.activiteit != .andere && !f.doorGedeputeerdeStaten

/-- Art. 3.178 lid 1 en 2: een omgevingsvergunning is nodig, tenzij een melding volstaat. -/
@[artikel "3.178"]
def art3_178_vergunningplicht (f : Art3_170_Feiten) : Bool :=
  art3_177_inhoudelijkeRegels f && !(f.lichtWerk.any art3_179_meldingsplicht)

/-- Het beperkingengebied in de beschrijving van de Omgevingswet. -/
@[artikel "2.9"]
def art2_9_gebied {L : Type} (ligtIn : L → Bool) : Omgevingswet.Gebied L :=
  { werk := .weg, aangewezenDoor := .provincie, regelsVanwegeWerk := true, ligtIn := ligtIn }

/-- Langs een gemeentelijke weg of waterschapsweg stelt de provincie geen regels. -/
theorem art3_170_alleen_provinciale_weg (f : Art3_170_Feiten)
    (h : f.ligging.provincialeWeg = false) : art3_170_regelsGesteld f = false := by
  simp [art3_170_regelsGesteld, art2_9_beperkingengebied, h]

/-- De engere lezing omvat nooit meer dan het koppelpunt. -/
theorem art3_177_regelsGesteld (f : Art3_170_Feiten) (h : art3_177_inhoudelijkeRegels f = true) :
    art3_170_regelsGesteld f = true := by
  simp only [art3_177_inhoudelijkeRegels, Bool.and_eq_true] at h
  exact h.1.1

/-- De lezingen lopen uiteen bij APV 2:46: voor rijden zonder rubberbanden over de berm van een
provinciale weg geldt alleen de zorgplicht. -/
theorem art3_173_berm_rijden :
    let f : Art3_170_Feiten :=
      { ligging := ⟨true, none, { hoortNaarAardBijWeg := true }⟩, activiteit := .andere }
    art3_170_regelsGesteld f = true ∧ art3_177_inhoudelijkeRegels f = false := by decide

/-- Art. 3.179 lid 2 geeft geen vrijstelling: wie de gesloten verharding openbreekt valt buiten de
melding en daarmee terug op de vergunningplicht van art. 3.178. -/
theorem art3_179_lid2_terug_naar_vergunning (f : Art3_170_Feiten) (w : Art3_179_Feiten)
    (hw : f.lichtWerk = some w) (hv : w.openbrekenGeslotenVerharding = true) :
    art3_178_vergunningplicht f = art3_177_inhoudelijkeRegels f := by
  simp [art3_178_vergunningplicht, hw, art3_179_meldingsplicht, hv]

/-- APV 5:20 lid 1: een standplaats op een provinciale weg heeft een provinciale
omgevingsvergunning nodig in plaats van de standplaatsvergunning van APV 5:18. -/
example : art3_178_vergunningplicht
    { ligging := ⟨true, none, { weg := true }⟩, activiteit := .standplaats } = true := by decide

end Wetgeving.ZuidHollandseOmgevingsverordening
