import Wetgeving.Rijk.Gemeentewet.H05.Commissies

/-!
# Gemeentewet, hoofdstuk VI: geldelijke voorzieningen voor raads- en commissieleden (art. 95, 96, 98 en 99)

Bron: BWBR0005416, toestand 31 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>
-/

namespace Wetgeving.Gemeentewet

/-- Wie aan de raad of een commissie deelneemt. -/
@[artikel "95" 1, artikel "95" 3, artikel "96" 1]
inductive Vergoedingsgerechtigde where
  | raadslid
  /-- Art. 95 lid 1: met verlof wegens zwangerschap, bevalling of ziekte. -/
  | raadslidMetVerlof
  /-- Art. 95 lid 3: raadslid en wethouder tegelijk (art. 13 lid 2). -/
  | raadslidTevensWethouder
  /-- Art. 96: commissielid. `lidRaadOfCollege`: hij zit ook in de raad of het college. -/
  | commissielid (lidRaadOfCollege : Bool)
  deriving DecidableEq, Repr

/-- Waarvoor de vergoeding is. -/
@[artikel "95" 1, artikel "96" 1]
inductive Vergoeding where
  /-- Voor het werk, en een tegemoetkoming in de kosten. -/
  | werkEnKosten
  /-- Per bijgewoonde commissievergadering, met reis- en verblijfkosten. -/
  | vergaderingEnReis
  deriving DecidableEq, Repr

/-- Art. 95 lid 1 en 3 en 96 lid 1 en 2: de vergoeding waarop recht bestaat. `vasteVergoeding`: de raad gaf het dagelijks bestuur van een
bestuurs- of andere commissie in een bijzonder geval een vaste vergoeding. -/
@[artikel "95" 1, artikel "95" 3, artikel "96" 1, artikel "96" 2]
def Vergoedingsgerechtigde.recht (vasteVergoeding : Bool) : Vergoedingsgerechtigde → List Vergoeding
  | .raadslid | .raadslidMetVerlof => [.werkEnKosten]
  | .raadslidTevensWethouder => []
  | .commissielid true => []
  | .commissielid false => .vergaderingEnReis :: if vasteVergoeding then [.werkEnKosten] else []

vereist Kieswet art "X 10" voor Vergoedingsgerechtigde.recht omdat "tijdelijk ontslag wegens zwangerschap, bevalling of ziekte"

/-- Tijdens het verlof van een raadslid betaalt de gemeente dus twee vergoedingen: aan hem en aan zijn vervanger. -/
example : [Vergoedingsgerechtigde.raadslidMetVerlof, .raadslid].flatMap (·.recht false) = [.werkEnKosten, .werkEnKosten] := by decide

/-- Art. 95 lid 2: bijzondere kosten en andere voorzieningen kan de raad regelen. Lid 4: steeds volgens de AMvB. -/
@[artikel "95" 2, artikel "95" 4]
def art95_verordeningGeldig (bijVerordening volgensAmvb : Bool) : Bool := bijVerordening && volgensAmvb

/-- Art. 96 lid 3: over de vergoeding per vergadering móét de AMvB regels geven, over de rest kan dat. -/
@[artikel "96" 3]
def art96_lid3_grondslag : Vergoeding → Grondwet.Opdracht
  | .vergaderingEnReis => ⟨.bijOfKrachtens, true⟩
  | .werkEnKosten => ⟨.bijOfKrachtens, false⟩

/-- Art. 98: de verordeningen over vergoedingen gaan naar gedeputeerde staten. De wet noemt ook art. 97, dat is vervallen. -/
@[artikel "98"]
def art98_naarGedeputeerdeStaten (artikel : String) : Bool := artikel ∈ ["95", "96", "97"]

/-- Wat een raads- of commissielid ten laste van de gemeente krijgt (art. 99). -/
@[artikel "99" 1, artikel "99" 2]
inductive Art99_Voordeel where
  /-- Lid 1: een vergoeding of tegemoetkoming. -/
  | vergoeding (krachtensWet : Bool)
  /-- Lid 2: een ander voordeel, zoals een laptop. -/
  | anderVoordeel (krachtensWet bijVerordening goedgekeurdDoorGS : Bool)
  deriving DecidableEq, Repr

/-- Art. 99: mag het? Een verordening helpt alleen bij andere voordelen, en pas na goedkeuring door gedeputeerde staten. -/
@[artikel "99" 1, artikel "99" 2]
def Art99_Voordeel.toegestaan : Art99_Voordeel → Bool
  | .vergoeding w => w
  | .anderVoordeel w v g => w || (v && Awb.art10_25_kanInWerkingTreden true g)

example : (Art99_Voordeel.anderVoordeel false true false).toegestaan = false ∧
    (Art99_Voordeel.anderVoordeel false true true).toegestaan = true := by decide

end Wetgeving.Gemeentewet
