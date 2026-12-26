import Basis.Verwijzing
import Wetgeving.Rijk.Omgevingswet.H01.Begrippen

/-!
# Bal, hoofdstuk 8: activiteiten rond rijkswegen

Bron: BWBR0041330, toestand van 18 december 2026. Voor APV 2:10 lid 6, 2:11 lid 3, 2:12 lid 3, 2:46 lid 2, 2:64
lid 4 en 5:20 lid 1. Gemeentelijke wegen hebben op grond van dit besluit geen beperkingengebied.
-/

namespace Wetgeving.BesluitActiviteitenLeefomgeving

/-- Activiteiten bij een rijksweg (art. 8.15 en 8.19). -/
inductive Wegactiviteit where
  /-- Art. 8.15 lid 1 onder a–c: bouwwerk, werk of object. `kleinOnzichtbaar`: boven of onder de
  weg, kleiner dan 2 m², niet zichtbaar vanaf de weg en zonder aantasting van de draagconstructie
  (art. 8.16 lid 2 onder a). -/
  | bouwwerkWerkOfObject (kleinOnzichtbaar : Bool)
  /-- Onder d: materieel, materialen of vaste substanties plaatsen of laten liggen. -/
  | materieel
  /-- Onder e. -/
  | werkzaamheden
  /-- Onder f. -/
  | andere
  /-- Art. 8.19: kabels en leidingen in de bodem. -/
  | kabelOfLeiding
  deriving DecidableEq, Repr

/-- Feiten over plaats en activiteit. -/
@[artikel "8.1"]
structure Art8_1_Feiten where
  /-- De weg is in beheer bij het Rijk. -/
  beheerRijk : Bool
  /-- De activiteit vindt plaats in het beperkingengebied van die weg. -/
  binnenBeperkingengebied : Bool
  activiteit : Wegactiviteit
  /-- Art. 8.15 lid 3 en 8.19 lid 2: door of namens de wegbeheerder voor aanleg, wijziging, beheer
  of verkeersregeling. -/
  doorWegbeheerder : Bool := false
  /-- Art. 8.16 lid 2 onder b: bestendig en regulier gebruik van gebouwen en erven buiten de
  verharding, zonder de daar genoemde ingrepen. -/
  bestendigGebruik : Bool := false
  /-- Art. 8.16 lid 2 onder c: op een verzorgingsplaats, zonder de daar genoemde ingrepen. -/
  verzorgingsplaats : Bool := false
  deriving DecidableEq, Repr

/-- Koppelpunt: het Bal stelt regels voor deze beperkingengebiedactiviteit bij een weg (art. 8.1
en de specifieke zorgplicht van art. 8.6, die voor elke activiteit geldt). -/
@[artikel "8.1"]
def art8_1_regelsGesteld (f : Art8_1_Feiten) : Bool := f.beheerRijk && f.binnenBeperkingengebied

/-- Art. 8.16: vergunningplicht. Voor materieel, "andere activiteiten" en kabels en leidingen is
er geen; voor materieel en kabels wel een meldplicht (art. 8.17, 8.20). -/
@[artikel "8.16"]
def art8_16_vergunningplicht (f : Art8_1_Feiten) : Bool :=
  art8_1_regelsGesteld f && !f.doorWegbeheerder && !f.bestendigGebruik && !f.verzorgingsplaats &&
    match f.activiteit with
    | .werkzaamheden => true
    | .bouwwerkWerkOfObject klein => !klein
    | .materieel | .andere | .kabelOfLeiding => false

/-- In de beschrijving van een beperkingengebied van de Omgevingswet. -/
@[artikel "8.1"]
def art8_1_gebied {L : Type} (ligtIn : L → Bool) : Omgevingswet.Gebied L :=
  { werk := .weg, aangewezenDoor := .rijk, regelsVanwegeWerk := true, ligtIn := ligtIn }

/-- Wie binnen zo'n gebied iets doet, verricht volgens bijlage A Omgevingswet een beperkingengebiedactiviteit bij dit soort werk, en niet bij een
ander soort. -/
theorem art8_1_gebied_werkt {L : Type} (ligtIn : L → Bool) (p : L) :
    Omgevingswet.art1_1_beperkingengebiedactiviteitBij [art8_1_gebied ligtIn] .weg p = ligtIn p ∧
      Omgevingswet.art1_1_beperkingengebiedactiviteitBij [art8_1_gebied ligtIn] .waterstaatswerk p = false := by
  constructor
  · simp [Omgevingswet.art1_1_beperkingengebiedactiviteitBij, art8_1_gebied, Omgevingswet.Gebied.beperkingengebied]
  · simp [Omgevingswet.art1_1_beperkingengebiedactiviteitBij, art8_1_gebied]

/-- Langs een gemeentelijke weg stelt het Bal nooit regels; de uitzonderingen in de APV voor
beperkingengebiedactiviteiten bij een weg kunnen daar alleen op een provinciale of
waterschapsverordening berusten. -/
theorem art8_1_gemeenteweg_niet (f : Art8_1_Feiten) (h : f.beheerRijk = false) :
    art8_1_regelsGesteld f = false := by simp [art8_1_regelsGesteld, h]

/-- Een standplaats op een verzorgingsplaats langs een rijksweg heeft geen omgevingsvergunning
nodig, maar valt wel onder regels van het Bal: APV 5:18 is er niet van toepassing (5:20 lid 1). -/
theorem art8_16_standplaats_verzorgingsplaats :
    let f : Art8_1_Feiten := { beheerRijk := true, binnenBeperkingengebied := true,
                               activiteit := .bouwwerkWerkOfObject false, verzorgingsplaats := true }
    art8_1_regelsGesteld f = true ∧ art8_16_vergunningplicht f = false := by decide

end Wetgeving.BesluitActiviteitenLeefomgeving
