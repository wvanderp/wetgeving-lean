import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.Advisering
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Awb, afdeling 3.7 (art. 3:46–3:50): motivering

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Hier staat ook art. 4:82, omdat dat dezelfde vraag beantwoordt: wanneer mag een verwijzing de motivering vervangen?
-/

namespace Wetgeving.Awb

open Wetgeving.AlgemeneTermijnenwet (einddag)

/-- Waaruit de motivering van (een onderdeel van) een besluit bestaat. -/
@[artikel "3:46", artikel "3:49", artikel "4:82"]
inductive Motiveringswijze where
  /-- Een eigen motivering. `deugdelijk` is een oordeel. -/
  | eigen (deugdelijk : Bool)
  /-- Art. 3:49: een verwijzing naar een advies dat met het oog op het besluit is uitgebracht. -/
  | verwijzingNaarAdvies (bevatMotivering kennisGegeven deugdelijk : Bool)
  /-- Art. 4:82: een verwijzing naar een vaste gedragslijn. -/
  | verwijzingNaarGedragslijn (neergelegdInBeleidsregel deugdelijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:46 met 3:49 en 4:82: het besluit berust op een deugdelijke motivering. Een verwijzing naar een advies
volstaat alleen als het advies zelf de motivering bevat en daarvan kennis is of wordt gegeven. Een verwijzing naar een
vaste gedragslijn volstaat alleen als die in een beleidsregel staat. -/
@[artikel "3:46", artikel "3:49", artikel "4:82"]
def art3_46_deugdelijk : Motiveringswijze → Bool
  | .eigen d => d
  | .verwijzingNaarAdvies bevat kennis d => bevat && kennis && d
  | .verwijzingNaarGedragslijn beleidsregel d => beleidsregel && d

/-- Een vaste gedragslijn die niet in een beleidsregel staat, moet in elk besluit opnieuw worden gemotiveerd. -/
theorem art4_82_ongeschrevenGedragslijn (d : Bool) :
    art3_46_deugdelijk (.verwijzingNaarGedragslijn false d) = false := rfl

/-- Wanneer de motivering is vermeld (art. 3:47 en 3:48). -/
@[artikel "3:47", artikel "3:48"]
inductive Motiveringsvermelding where
  /-- Art. 3:47 lid 1: bij de bekendmaking. -/
  | bijBekendmaking
  /-- Art. 3:47 lid 3: later, omdat de spoed vermelding bij de bekendmaking niet toeliet. -/
  | naSpoed (dag : Dag)
  /-- Art. 3:48 lid 1: niet, omdat daaraan redelijkerwijs geen behoefte bestaat. `verzocht`: een belanghebbende vroeg
  binnen een redelijke termijn om de motivering; `alsnogSpoedig`: zij is zo spoedig mogelijk verstrekt (lid 2). -/
  | achterwege (geenBehoefte verzocht alsnogSpoedig : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:47 lid 3: de laatste dag om de motivering na te sturen: een week na de bekendmaking. -/
@[artikel "3:47" 3]
def art3_47_lid3_uitersteDag (bekendgemaakt : Dag) : Option Dag := einddag bekendgemaakt (.weken 1)

/-- Art. 3:47 lid 1 en 3 en 3:48: de motivering is op tijd vermeld. `spoed` is lid 3: de vereiste spoed stond aan
vermelding bij de bekendmaking in de weg. Voor de nagezonden motivering gelden art. 3:41–3:43 overeenkomstig (lid 4). -/
@[artikel "3:47" 1, artikel "3:47" 3, artikel "3:47" 4, artikel "3:48" 1, artikel "3:48" 2]
def art3_47_48_vermeld (bekendgemaakt : Dag) (spoed : Bool) : Motiveringsvermelding → Bool
  | .bijBekendmaking => true
  | .naSpoed d => spoed && (art3_47_lid3_uitersteDag bekendgemaakt).any (d ≤ ·)
  | .achterwege geenBehoefte verzocht alsnog => geenBehoefte && (!verzocht || alsnog)

/-- Art. 3:47 lid 2: het wettelijk voorschrift waarop het besluit berust, wordt zo mogelijk vermeld. -/
@[artikel "3:47" 2]
def art3_47_lid2_grondslag (mogelijk vermeld : Bool) : Bool := !mogelijk || vermeld

/-- Een advies dat met het oog op het besluit is uitgebracht (art. 3:50). -/
@[artikel "3:50"]
structure Art3_50_Advies where
  /-- Krachtens wettelijk voorschrift uitgebracht. -/
  krachtensVoorschrift : Bool
  /-- Het besluit wijkt van het advies af. -/
  afgeweken : Bool
  /-- De motivering vermeldt de afwijking. -/
  afwijkingVermeld : Bool := false
  /-- De motivering vermeldt de redenen daarvoor. -/
  redenenVermeld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:50: afwijken van een wettelijk voorgeschreven advies vraagt vermelding, met de redenen. -/
@[artikel "3:50"]
def art3_50_voldaan (a : Art3_50_Advies) : Bool :=
  !(a.krachtensVoorschrift && a.afgeweken) || (a.afwijkingVermeld && a.redenenVermeld)

/-- Afdeling 3.7: het besluit is deugdelijk gemotiveerd en dat is vermeld. De afdeling geldt alleen voor besluiten die
geen algemeen verbindend voorschrift zijn (art. 3:1). -/
@[artikel "3:46", artikel "3:47", artikel "3:48", artikel "3:49", artikel "3:50"]
def afdeling3_7_voldaan (h : Art3_1_Handeling) (m : Motiveringswijze) (bekendgemaakt : Dag) (spoed : Bool)
    (v : Motiveringsvermelding) (adviezen : List Art3_50_Advies) : Bool :=
  !art3_1_afdelingGeldt h 7 false ||
    (art3_46_deugdelijk m && art3_47_48_vermeld bekendgemaakt spoed v && adviezen.all art3_50_voldaan)

/-- Dat vermelding achterwege kan blijven, ontslaat niet van de motivering zelf: art. 3:48 raakt art. 3:46 niet. -/
theorem art3_48_motiveringBlijftNodig (m : Motiveringswijze) (b : Dag) (s : Bool) (l : List Art3_50_Advies)
    (h : art3_46_deugdelijk m = false) :
    afdeling3_7_voldaan .anderBesluit m b s (.achterwege true false false) l = false := by
  simp [afdeling3_7_voldaan, h, art3_1_afdelingGeldt]

set_option maxRecDepth 8000 in
/-- Een met spoed bekendgemaakt besluit van vrijdag 22 maart 2024: de week eindigt op Goede Vrijdag, zodat de motivering
nog op dinsdag 2 april kan komen. -/
example : (art3_47_lid3_uitersteDag (Datum.nr ⟨2024, 3, 22⟩)).map Kalender.datumVan = some ⟨2024, 4, 2⟩ := by decide

end Wetgeving.Awb
