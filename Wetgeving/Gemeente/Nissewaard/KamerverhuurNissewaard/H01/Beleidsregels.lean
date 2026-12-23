import Basis.Verwijzing
import Basis.Looptijd

/-!
# Beleidsregels APV Kamerverhuur 2022 (CVDR675030/1)

Vastgesteld door het college op 22 maart 2022, geldend van 1 april 2022 zonder einddatum. Art. 3
vult in wanneer de woon- en leefsituatie "in ieder geval" op ontoelaatbare wijze nadelig wordt
beïnvloed (APV 2:37b lid 3 onder a). Art. 4 en 5 (voorschriften en inhoud van de vergunning) zijn
niet uitgewerkt; geen APV-norm toetst eraan.
-/

namespace Wetgeving.KamerverhuurNissewaard

/-- Art. 9: de looptijd. -/
@[artikel "9"]
def beleidsregels_looptijd : Looptijd := ⟨⟨2022, 4, 1⟩, none⟩

/-- De feiten over een voorgenomen verkamering. Afstanden zijn in hele meters, oppervlakten van
fietsplaatsen in dm². -/
structure Verkamering where
  bewoners : Nat
  /-- Onder a: een aangrenzende bewoonde woning raakt ingesloten door kamergewijs bewoonde
  woningen. -/
  sluitWoningIn : Bool := false
  /-- Onder b: afsluitbare voorziening voor huishoudelijk afval op eigen terrein; "adequaat" is een
  oordeel van het college. -/
  adequateAfvalvoorziening : Bool := true
  /-- Onder c: aantal (brom)fietsparkeerplaatsen op eigen terrein en de kleinste oppervlakte. -/
  fietsplaatsen : Nat
  oppervlakteFietsplaats : Nat := 150
  /-- Onder c ii: een inpandige stalling ligt in een bestemde ruimte, ten hoogste op de begane
  grond. Ook waar als er geen inpandige stalling is. -/
  inpandigeStallingInOrde : Bool := true
  /-- Onder d: bezettingsgraad (procent) uit verkeerskundig onderzoek. -/
  bezettingsgraadParkeren : Nat
  /-- Onder e: isolatie volgens NEN 5077 na maatregelen, in dB; lucht- en contactgeluid. -/
  luchtgeluidIsolatie : Nat
  contactgeluidNiveau : Nat
  /-- Onder f, art. 1 onder 2: een woning die met andere woon- of bedrijfsruimten één pand vormt. -/
  flatwoning : Bool := false
  /-- Onder g: gebruiksoppervlakte wonen in m². -/
  gebruiksoppervlakte : Nat
  /-- Onder h: afstand tot het zwaartepunt van het dichtstbijzijnde kamergewijs bewoonde pand. -/
  afstandKamerpand : Option Nat := none
  /-- Onder h: afstand tot het zwaartepunt van de dichtstbijzijnde bestaande woning. -/
  afstandWoning : Option Nat := none
  deriving DecidableEq, Repr

/-- Onder c. -/
@[artikel "3" 2]
def art3_lid2_c (v : Verkamering) : Bool :=
  !(decide (v.bewoners ≤ v.fietsplaatsen) && decide (150 ≤ v.oppervlakteFietsplaats) &&
    v.inpandigeStallingInOrde)

/-- Onder e: minder dan 52 dB luchtgeluidisolatie of meer dan 54 dB contactgeluid. -/
@[artikel "3" 2]
def art3_lid2_e (v : Verkamering) : Bool :=
  decide (v.luchtgeluidIsolatie < 52) || decide (54 < v.contactgeluidNiveau)

/-- Onder h: binnen of geraakt door een cirkel van 40 meter rond "een bestaand kamersgewijs bewoond
pand en/of bestaande woning". -/
@[artikel "3" 2]
def art3_lid2_h (v : Verkamering) : Bool :=
  v.afstandKamerpand.any (fun d => decide (d ≤ 40)) || v.afstandWoning.any (fun d => decide (d ≤ 40))

/-- **Koppelpunt APV 2:37b lid 3 onder a**, art. 3 lid 2: een geval waarin "in ieder geval sprake" is
van een ontoelaatbare nadelige beïnvloeding. -/
@[artikel "3" 2]
def art3_lid2_ontoelaatbaar (v : Verkamering) : Bool :=
  v.sluitWoningIn || !v.adequateAfvalvoorziening || art3_lid2_c v ||
    decide (80 ≤ v.bezettingsgraadParkeren) || art3_lid2_e v || v.flatwoning ||
    decide (v.gebruiksoppervlakte < 18 * v.bewoners) || art3_lid2_h v

/-- Art. 8: het college kan gemotiveerd afwijken als strikte toepassing door bijzondere
omstandigheden onredelijk is. Dat is een oordeel van het college. -/
@[artikel "3"]
def art3_art8_ontoelaatbaar (v : Verkamering) (hardheidsclausule : Bool) : Bool :=
  art3_lid2_ontoelaatbaar v && !hardheidsclausule

/-- **Bevinding.** Onder h noemt naast kamerpanden ook "bestaande woning". Letterlijk (en ook volgens
de toelichting) moet elke aanvraag binnen 40 meter van een gewone woning worden geweigerd, hoe goed
het plan verder ook is. In een woonwijk is dat bijna overal. -/
theorem art3_lid2_h_bestaandeWoning (v : Verkamering) (d : Nat) (h : v.afstandWoning = some d)
    (hd : d ≤ 40) : art3_lid2_ontoelaatbaar v = true := by
  simp [art3_lid2_ontoelaatbaar, art3_lid2_h, h, hd]

/-- Vier bewoners op 80 m² met vier fietsplaatsen, vrijstaand: geen grond. Met vijf bewoners is er te
weinig oppervlakte, en een kamerpand op 40 meter staat in de weg; op 41 meter niet. -/
def voorbeeldVerkamering : Verkamering :=
  { bewoners := 4, fietsplaatsen := 5, bezettingsgraadParkeren := 60, luchtgeluidIsolatie := 52,
    contactgeluidNiveau := 54, gebruiksoppervlakte := 80 }

example : art3_lid2_ontoelaatbaar voorbeeldVerkamering = false ∧
    art3_lid2_ontoelaatbaar { voorbeeldVerkamering with bewoners := 5 } = true ∧
    art3_lid2_ontoelaatbaar { voorbeeldVerkamering with afstandKamerpand := some 40 } = true ∧
    art3_lid2_ontoelaatbaar { voorbeeldVerkamering with afstandKamerpand := some 41 } = false := by
  decide

end Wetgeving.KamerverhuurNissewaard
