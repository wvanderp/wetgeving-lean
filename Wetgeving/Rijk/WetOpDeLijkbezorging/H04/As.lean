import Basis.Verwijzing
/-!
# Wet op de lijkbezorging, art. 58–60, 66, 66a, 66b en 81: as en verstrooiing

Bron: BWBR0005009, toestand 1 januari 2022, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005009/2024-02-09>
-/

namespace Wetgeving.WetOpDeLijkbezorging

/-- Waar de as zich bevindt. -/
inductive Berging where
  /-- Art. 58 lid 2 en 60: in een asbus. -/
  | asbus
  /-- Art. 58 lid 3: een deel, op verzoek van een nabestaande anders geborgen. -/
  | andersGeborgen
  deriving DecidableEq, Repr

/-- As van een gecremeerd lijk. `menselijkLijk = false`: bijvoorbeeld as van een huisdier. -/
structure As where
  menselijkLijk : Bool
  berging : Berging
  deriving DecidableEq, Repr

/-- Wie verstrooit, of in wiens opdracht. -/
inductive Verstrooier where
  /-- Art. 66a lid 2 a en c: houder van een crematorium of plaats van bijzetting. -/
  | houder
  /-- Art. 66a lid 2 b: de nabestaande die de zorg voor de asbus heeft, of in diens opdracht. -/
  | zorgdragendeNabestaande
  | ander
  deriving DecidableEq, Repr

/-- De bestemming van een terrein. -/
structure Terrein where
  /-- Bestemd om permanent as op te verstrooien. -/
  bestemdPermanent : Bool
  /-- Art. 66b: vergunning van burgemeester en wethouders voor die bestemming. -/
  vergunning : Bool
  openZee : Bool := false
  deriving DecidableEq, Repr

/-- **Koppelpunt APV 5:35** (`permanentBestemdTerrein`): art. 66b, met de vergunning. -/
@[artikel "66b"]
def art66b_permanentTerrein (t : Terrein) : Bool := t.bestemdPermanent && t.vergunning

/-- **Koppelpunt APV 5:35** (`verstrooitAsVolgensWet`): as als bedoeld in de wet. Ook de anders geborgen
as van art. 58 lid 3 is as in de zin van de wet. -/
def asVolgensWet (a : As) : Bool := a.menselijkLijk

/-- Art. 66a: de verstrooiing van as uit een asbus is toegestaan. -/
@[artikel "66a"]
def art66a_toegestaan (v : Verstrooier) (t : Terrein) : Bool :=
  match v with
  | .zorgdragendeNabestaande => true
  | .houder => art66b_permanentTerrein t || t.openZee
  | .ander => false

/-- Art. 66a regelt alleen "de as in een asbus". Voor anders geborgen as (art. 58 lid 3) stelt de wet
geen regels over het verstrooien. -/
@[artikel "66a"]
def art66a_overtreding (a : As) (v : Verstrooier) (t : Terrein) : Bool :=
  asVolgensWet a && a.berging == .asbus && !art66a_toegestaan v t

/-- **Aanvulling op APV 5:35**: een houder mag op land nooit buiten een permanent terrein verstrooien.
Incidentele asverstrooiing in de zin van de APV is dus altijd verstrooiing door of voor de nabestaande,
of een overtreding van art. 66a (strafbaar volgens art. 81 onder 7°). -/
theorem houder_nooitIncidenteel (a : As) (t : Terrein) (hm : a.menselijkLijk = true)
    (hb : a.berging = .asbus) (hz : t.openZee = false) (ht : art66b_permanentTerrein t = false) :
    art66a_overtreding a .houder t = true := by
  simp [art66a_overtreding, asVolgensWet, art66a_toegestaan, hm, hb, hz, ht]

/-- **Koppelpunt APV 5:36 lid 3** (`verzoekZorgdragendeNabestaande`): de verzoeker is de nabestaande
aan wie de asbus ter beschikking is gesteld (art. 59 lid 2 c, 63 lid 1) of die de as uit het
buitenland liet bergen (art. 60 lid 2). Van anders geborgen as bestaat geen asbus, en dus geen
nabestaande die daar de zorg voor draagt. -/
def zorgdragendeNabestaande (nabestaande asbusTerBeschikkingOfUitBuitenland : Bool) (a : As) : Bool :=
  nabestaande && asbusTerBeschikkingOfUitBuitenland && a.berging == .asbus

/-- Art. 59 lid 1 en 60 lid 2: de asbus wordt minstens een maand bewaard, behalve met ontheffing van de
officier van justitie (art. 59 lid 4). `maandVerstreken` telt vanaf het bergen, of vanaf de invoer. -/
@[artikel "59", artikel "60"]
def art59_60_magBestemmen (maandVerstreken ontheffingOvj : Bool) : Bool :=
  maandVerstreken || ontheffingOvj

end Wetgeving.WetOpDeLijkbezorging
