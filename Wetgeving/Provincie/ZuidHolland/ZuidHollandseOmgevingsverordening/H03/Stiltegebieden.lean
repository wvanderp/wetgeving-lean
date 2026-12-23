import Basis.Verwijzing
/-!
# Zuid-Hollandse Omgevingsverordening, afdeling 3.2: stiltegebieden

Bron: CVDR703362 versie 1, art. 3.11–3.17 en het begrip toestel uit bijlage I. Voor APV 4:6 lid 3
(geluidhinder) en 5:33 lid 4 onder b (motorrijtuigen in natuurgebieden). De ligging van de
stiltegebieden staat op een kaart (art. 2.1) en is een feit.
-/

namespace Wetgeving.ZuidHollandseOmgevingsverordening

/-- Wat geluid maakt, voor zover het onderscheid ertoe doet. -/
inductive Geluidsbron where
  /-- Art. 3.16 lid 2 onder a: airgun of andere knalapparatuur. -/
  | knalapparatuur
  /-- Onder b: elektrisch versterkt geluid, muziekinstrument of omroepinstallatie. -/
  | versterktGeluid
  /-- Onder c: modelvliegtuig, -boot of -auto met verbrandingsmotor. -/
  | modelMetVerbrandingsmotor
  /-- Onder d. -/
  | schietwapen
  /-- Een ander apparaat dat door andere dan menselijke energie geluidhinder kan geven. -/
  | anderApparaat
  /-- Bijlage I, toestel: uitgezonderd. -/
  | luchtvaartuig
  | motorrijtuig
  /-- Geluid door menselijke energie, zoals roepen of zingen. -/
  | menselijkeEnergie
  deriving DecidableEq, Repr

/-- Bijlage I en art. 3.16 lid 2: toestel. "Toestel dat bij gebruik anders dan door menselijke
energie geluidhinder kan veroorzaken, een luchtvaartuig of motorrijtuig daaronder niet
begrepen". -/
@[artikel "1.1"]
def art1_1_toestel : Geluidsbron → Bool
  | .luchtvaartuig | .motorrijtuig | .menselijkeEnergie => false
  | _ => true

/-- **Koppelpunt APV 5:33 lid 4 onder b**, "motorrijtuigen die bij of krachtens die verordening
zijn aangewezen als toestel": die zijn er niet, want de definitie sluit motorrijtuigen uit. De
uitzondering van APV 5:33 is op de peildatum dus leeg. -/
theorem art1_1_motorrijtuig_geen_toestel : art1_1_toestel .motorrijtuig = false := rfl

/-- Waar met een motorrijtuig wordt gereden (art. 3.16 lid 1 onder b). -/
inductive Rijplaats where
  | weg
  /-- Een weg die krachtens de Wegenverkeerswet 1994 alleen openstaat voor voetgangers of
  fietsers: die telt niet als weg. -/
  | voetOfFietspad
  /-- Een andere weg of een ander terrein, open voor bestemmingsverkeer. -/
  | bestemmingsverkeer
  | elders
  deriving DecidableEq, Repr

/-- Art. 3.16 lid 1: stiltegebiedactiviteiten met vergunningplicht. -/
@[artikel "3.16" 1]
inductive Stilteactiviteit where
  /-- Onder a; `kanVerstoren`: de natuurlijke geluiden kunnen worden verstoord. -/
  | toestel (bron : Geluidsbron) (kanVerstoren : Bool)
  | rijden (plaats : Rijplaats)
  /-- Onder c en d: een toertocht houden of eraan deelnemen. -/
  | toertocht
  | waterscooter
  /-- Onder f: varen met een snelle motorboot (km per uur). -/
  | snelleMotorboot (kmPerUur : Nat)
  /-- Een activiteit die niet in de lijst staat. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 3.16 lid 1: de activiteit staat in de lijst. -/
@[artikel "3.16" 1]
def art3_16_aangewezen : Stilteactiviteit → Bool
  | .toestel b kanVerstoren => art1_1_toestel b && kanVerstoren
  | .rijden p => p == .elders || p == .voetOfFietspad
  | .toertocht | .waterscooter => true
  | .snelleMotorboot v => decide (9 < v)
  | .andere => false

/-- Feiten voor de vrijstellingen van art. 3.17. -/
@[artikel "3.17"]
structure Art3_17_Feiten where
  /-- Lid 1 onder a: in of bij een woning, op 50 meter niet hoorbaar. -/
  bijWoningNietHoorbaarOp50m : Bool := false
  /-- Lid 1 onder b: schietwapen als noodsein in nood of volgens de regels voor de jacht. -/
  noodseinOfJacht : Bool := false
  /-- Lid 2 onder a–e: landbouw, beroepsvisserij, drinkwater, energie, infrastructuur, telecom,
  bouw of gebiedsbeheer. -/
  beroepsmatigOfBeheer : Bool := false
  /-- Lid 3 onder a en b: openbare veiligheid, dreigend gevaar of opsporing. -/
  veiligheidOfOpsporing : Bool := false
  /-- Lid 4: gehandicaptenvoertuig voor het vervoer van een gehandicapte. -/
  gehandicaptenvoertuig : Bool := false
  /-- Lid 5: elektrisch aangedreven motorrijtuig, waterscooter of motorboot. -/
  elektrisch : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3.17: vrijgesteld van het verbod van art. 3.16. -/
@[artikel "3.17"]
def art3_17_vrijgesteld (a : Stilteactiviteit) (f : Art3_17_Feiten) : Bool :=
  match a with
  | .toestel b _ => f.bijWoningNietHoorbaarOp50m || (b == .schietwapen && f.noodseinOfJacht) ||
      f.beroepsmatigOfBeheer || f.veiligheidOfOpsporing
  | .rijden _ => f.beroepsmatigOfBeheer || f.veiligheidOfOpsporing || f.gehandicaptenvoertuig ||
      f.elektrisch
  | .toertocht => f.elektrisch
  | .waterscooter | .snelleMotorboot _ => f.veiligheidOfOpsporing || f.elektrisch
  | .andere => false

/-- Art. 3.16 en 3.17: in een stiltegebied is een omgevingsvergunning nodig. -/
@[artikel "3.16"]
def art3_16_vergunningplicht (inStiltegebied : Bool) (a : Stilteactiviteit) (f : Art3_17_Feiten) :
    Bool := inStiltegebied && art3_16_aangewezen a && !art3_17_vrijgesteld a f

/-- **Koppelpunt APV 4:6 lid 3.** De verordening voorziet in geluid in een stiltegebied als de
activiteit is aangewezen (ook als art. 3.17 haar vrijstelt: dan is zij uitdrukkelijk toegestaan),
of als het geluid de stilte significant kan verstoren (zorgplicht, art. 3.14). -/
@[artikel "3.14"]
def art3_14_voorzietGeluid (inStiltegebied : Bool) (a : Stilteactiviteit)
    (significanteVerstoring : Bool) : Bool :=
  inStiltegebied && (art3_16_aangewezen a || significanteVerstoring)

/-- Buiten stiltegebieden regelt de verordening geen geluid van toestellen; APV 4:6 geldt daar. -/
theorem art3_14_buiten_stiltegebied (a : Stilteactiviteit) (s : Bool) :
    art3_14_voorzietGeluid false a s = false := rfl

/-- Rijden met een crossmotor door een stiltegebied is wel verboden, maar als eigen onderdeel van
art. 3.16 en niet als gebruik van een toestel. Een elektrische crossmotor is vrijgesteld. -/
theorem art3_16_crossmotor :
    art3_16_vergunningplicht true (.rijden .elders) {} = true ∧
    art3_16_vergunningplicht true (.toestel .motorrijtuig true) {} = false ∧
    art3_16_vergunningplicht true (.rijden .elders) { elektrisch := true } = false := by decide

end Wetgeving.ZuidHollandseOmgevingsverordening
