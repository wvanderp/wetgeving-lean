import Basis.Verwijzing
import Wetgeving.Rijk.Omgevingswet.H01.Begrippen

/-!
# Bal, hoofdstuk 6: activiteiten in of bij waterstaatswerken in beheer bij het Rijk

Bron: BWBR0041330, toestand van 18 december 2026. Voor APV 2:10 lid 6, 2:11 lid 3, 2:12 lid 3, 2:46 lid 2, 5:20
lid 1, 5:24 lid 4, 5:25 lid 3 en 5:30 lid 2. Rijkswateren zijn aangewezen in art. 3.1 en bijlage II
Omgevingsbesluit; de beperkingengebieden in de Omgevingsregeling. Of een plaats binnen zo'n gebied
ligt is een (geografisch) feit.
-/

namespace Wetgeving.BesluitActiviteitenLeefomgeving

/-- Het soort rijkswaterstaatswerk waarbij de activiteit plaatsvindt (art. 6.17, 6.18). -/
inductive Rijkswaterwerk where
  | oppervlaktewaterGeenKanaal | kanaal | waterkering
  deriving DecidableEq, Repr

/-- Activiteiten in het beperkingengebied. -/
inductive Wateractiviteit where
  /-- Art. 6.16 lid 1 onder a: bouwen of in stand houden van een bouwwerk (m²). -/
  | bouwwerk (oppervlakteM2 : Nat)
  /-- Onder b en c: ander werk of object (m²), al dan niet met een vaste fundering. -/
  | werkOfObject (oppervlakteM2 : Nat) (vasteFundering : Bool)
  /-- Art. 6.17 lid 1 onder d: steiger, vlonder of aanmeervoorziening. -/
  | steiger (binnenVaarweg alleenDoorEenHuishouden : Bool)
  /-- Art. 6.17 lid 1 onder e: permanent afmeren van een woonschip of ander drijvend werk, in een
  oppervlaktewaterlichaam dat bij ministeriële regeling is aangewezen. -/
  | permanentAfmeren (aangewezenWater : Bool)
  /-- Art. 6.17a: hetzelfde, in het voormalig bergend deel van het rivierbed van de grote rivieren dat bij ministeriële regeling is aangewezen.
  `bestondVoorJuli2026`: het schip lag er voor 1 juli 2026 al en er is naar aard en omvang niets veranderd. -/
  | permanentAfmerenVoormaligRivierbed (bestondVoorJuli2026 : Bool)
  /-- Art. 6.57 lid 1 onder a: werkzaamheden. -/
  | werkzaamheden
  /-- Art. 6.57 lid 1 onder b: materieel of materialen plaatsen of laten liggen; `winter`: tussen
  1 oktober en 1 april. -/
  | materieel (winter : Bool)
  /-- Art. 6.57 lid 1 onder c: andere activiteiten, zoals afmeren of zwemmen. -/
  | andere
  deriving DecidableEq, Repr

/-- Feiten over plaats en activiteit. -/
@[artikel "6.1"]
structure Art6_1_Feiten where
  /-- Het waterstaatswerk is in beheer bij het Rijk. -/
  beheerRijk : Bool
  /-- De activiteit vindt plaats in het beperkingengebied van dat werk. -/
  binnenBeperkingengebied : Bool
  werk : Rijkswaterwerk
  activiteit : Wateractiviteit
  /-- Art. 6.16 lid 4 en 6.57 lid 2: onderhoud of herstel door of namens de waterbeheerder. -/
  onderhoudDoorBeheerder : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6.1 lid 1: hoofdstuk 6 gaat over deze activiteit. -/
@[artikel "6.1" 1]
def art6_1_vanToepassing (f : Art6_1_Feiten) : Bool := f.beheerRijk && f.binnenBeperkingengebied

/-- Koppelpunt: het Bal stelt regels voor deze beperkingengebiedactiviteit bij een
waterstaatswerk. Art. 6.6 geeft een specifieke zorgplicht voor *elke* activiteit van art. 6.1 en
art. 6.57 onder c vangt "andere activiteiten" op; het soort activiteit doet er dus niet toe. -/
@[artikel "6.1"]
def art6_1_regelsGesteld (f : Art6_1_Feiten) : Bool := art6_1_vanToepassing f

/-- Art. 6.17, 6.17a, 6.18, 6.58 en 6.59: vergunningplicht (art. 5.1 lid 2 onder f 2° Ow). Uitgewerkt voor
de activiteiten hierboven. -/
@[artikel "6.17", artikel "6.17a", artikel "6.18", artikel "6.58", artikel "6.59"]
def art6_17_vergunningplicht (f : Art6_1_Feiten) : Bool :=
  art6_1_vanToepassing f && !f.onderhoudDoorBeheerder &&
    match f.werk, f.activiteit with
    | .oppervlaktewaterGeenKanaal, .bouwwerk m => decide (30 < m)
    | .oppervlaktewaterGeenKanaal, .werkOfObject m vast => decide (30 < m) || vast
    | .oppervlaktewaterGeenKanaal, .steiger binnen huishouden => binnen || !huishouden
    | .oppervlaktewaterGeenKanaal, .permanentAfmeren aangewezen => aangewezen
    | .oppervlaktewaterGeenKanaal, .permanentAfmerenVoormaligRivierbed bestond => !bestond
    /- Kanaal (6.17 lid 2) en waterkering (6.18): alle bouwwerken, werken en objecten, dus ook een
    permanent afgemeerd schip, dat lid 1 onder e tot de activiteiten van art. 6.16 rekent. -/
    | _, .bouwwerk _ | _, .werkOfObject _ _ | _, .steiger _ _ | _, .permanentAfmeren _
    | _, .permanentAfmerenVoormaligRivierbed _ => true
    | .waterkering, .werkzaamheden | .waterkering, .materieel _ => true
    | _, .materieel winter => winter
    | _, _ => false

/-- In de beschrijving van een beperkingengebied van de Omgevingswet: het Rijk heeft het gebied
rond het waterstaatswerk aangewezen en er gelden regels. -/
@[artikel "6.1"]
def art6_1_gebied {L : Type} (ligtIn : L → Bool) : Omgevingswet.Gebied L :=
  { werk := .waterstaatswerk, aangewezenDoor := .rijk, regelsVanwegeWerk := true, ligtIn := ligtIn }

/-- Wie binnen zo'n gebied iets doet, verricht volgens bijlage A Omgevingswet een beperkingengebiedactiviteit bij dit soort werk, en niet bij een
ander soort. -/
theorem art6_1_gebied_werkt {L : Type} (ligtIn : L → Bool) (p : L) :
    Omgevingswet.art1_1_beperkingengebiedactiviteitBij [art6_1_gebied ligtIn] .waterstaatswerk p = ligtIn p ∧
      Omgevingswet.art1_1_beperkingengebiedactiviteitBij [art6_1_gebied ligtIn] .weg p = false := by
  constructor
  · simp [Omgevingswet.art1_1_beperkingengebiedactiviteitBij, art6_1_gebied, Omgevingswet.Gebied.beperkingengebied]
  · simp [Omgevingswet.art1_1_beperkingengebiedactiviteitBij, art6_1_gebied]

/-- Zwemmen in een rijkswater valt onder de regels van het Bal, al is er geen vergunning voor
nodig. APV 5:30 en 5:25 wijken dus voor heel het beperkingengebied van rijkswateren, en gelden
alleen elders. -/
theorem art6_1_zwemmen :
    let f : Art6_1_Feiten := { beheerRijk := true, binnenBeperkingengebied := true,
                               werk := .oppervlaktewaterGeenKanaal, activiteit := .andere }
    art6_1_regelsGesteld f = true ∧ art6_17_vergunningplicht f = false := by decide

/-- **Een woonschip dat er al lag, heeft geen vergunning van het Rijk nodig, een nieuw wel** (art. 6.17a). De regels van hoofdstuk 6 gelden voor allebei.
Of de gemeente het schip er laat liggen, is een andere vraag. -/
theorem art6_17a_bestaandWoonschip (bestond : Bool) :
    let f : Art6_1_Feiten := { beheerRijk := true, binnenBeperkingengebied := true, werk := .oppervlaktewaterGeenKanaal,
                               activiteit := .permanentAfmerenVoormaligRivierbed bestond }
    art6_17_vergunningplicht f = !bestond ∧ art6_1_regelsGesteld f = true ∧
      art6_17_vergunningplicht { f with werk := .kanaal } = true := by cases bestond <;> decide

/-- Wat vergunningplichtig is, valt altijd onder de regels. -/
theorem art6_17_binnen_regels (f : Art6_1_Feiten) (h : art6_17_vergunningplicht f = true) :
    art6_1_regelsGesteld f = true := by
  simp only [art6_17_vergunningplicht, Bool.and_eq_true] at h
  exact h.1.1

end Wetgeving.BesluitActiviteitenLeefomgeving
