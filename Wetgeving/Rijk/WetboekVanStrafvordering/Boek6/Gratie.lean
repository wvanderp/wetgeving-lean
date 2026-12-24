import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.Algemeen

/-!
# Wetboek van Strafvordering, Boek 6, hoofdstuk 7: gratie (art. 6:7:1–6:7:8)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024. De bevoegdheid zelf staat in art. 122 Grondwet; de procedure in de Gratiewet.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (maand jaar)

/-- Waarvoor gratie wordt gevraagd (art. 6:7:1). -/
@[artikel "6:7:1" 1, artikel "6:7:1" 2, artikel "6:7:1" 3]
inductive Gratieobject where
  /-- Een vrijheidsstraf in dagen; ook een voorwaardelijke waarvan de uitvoering is bevolen. -/
  | vrijheidsstraf (dagen : Nat)
  | taakstraf
  | geldboete (euro : Nat) (onvoorwaardelijk : Bool)
  | bijkomendeStraf
  /-- Lid 1 onder b: onttrekking, ontneming, tbs met verpleging, ISD of vrijheidsbeperking. -/
  | genoemdeMaatregel
  /-- De schadevergoedingsmaatregel. -/
  | schadevergoedingsmaatregel
  /-- Bijvoorbeeld tbs met voorwaarden. -/
  | andereMaatregel
  deriving DecidableEq, Repr

/-- Art. 6:7:1: is gratie mogelijk? Niet voor onvoorwaardelijke boeten tot en met € 340 en niet voor andere maatregelen dan genoemd. -/
@[artikel "6:7:1" 1, artikel "6:7:1" 2, artikel "6:7:1" 3]
def Gratieobject.mogelijk : Gratieobject → Bool
  | .geldboete euro onvoorwaardelijk => !(onvoorwaardelijk && decide (euro ≤ 340))
  | .schadevergoedingsmaatregel | .andereMaatregel => false
  | _ => true

/-- **Kleine boeten vallen niet buiten elke genade**: waar geen gratie kan, mag de minister de inning stoppen (art. 6:1:11). -/
theorem art6_7_1_kleineBoete (e : Nat) (h : e ≤ 340) : art6_1_11_beeindigen (Gratieobject.geldboete e true).mogelijk false = true := by
  simp [Gratieobject.mogelijk, art6_1_11_beeindigen, h]

/-- Een verzoekschrift om gratie (art. 6:7:2 en 6:7:3). -/
@[artikel "6:7:2" 1, artikel "6:7:2" 2, artikel "6:7:3"]
structure Gratieverzoek where
  object : Gratieobject
  tenuitvoerleggingBegonnen : Bool
  /-- Lid 2: een jaar na de onherroepelijkheid nog niet begonnen, anders dan op zijn eigen verzoek. -/
  jaarNietBegonnen : Bool := false
  /-- Art. 6:7:3 a -/ ongeoorloofdAfwezig : Bool := false
  /-- b -/ zitAlVast : Bool := false
  /-- c -/ eerderBeslist : Bool := false
  /-- d en e: uitlevering loopt, of de uitvoering is overgedragen. -/ inHetBuitenland : Bool := false
  deriving DecidableEq, Repr

/-- **Art. 6:7:2 en 6:7:3: schort het verzoek de straf op?** Bij een vrijheidsstraf tot en met zes maanden of een taakstraf die nog niet begon, of als de staat
een jaar liet liggen. -/
@[artikel "6:7:2" 1, artikel "6:7:2" 2, artikel "6:7:3"]
def Gratieverzoek.schortOp (g : Gratieverzoek) : Bool :=
  !(g.ongeoorloofdAfwezig || g.zitAlVast || g.eerderBeslist || g.inHetBuitenland) &&
    ((!g.tenuitvoerleggingBegonnen && match g.object with
      | .vrijheidsstraf d => decide (d ≤ maand 6)
      | .taakstraf => true
      | _ => false) || g.jaarNietBegonnen)

/-- **Een tweede gratieverzoek houdt de cel nooit tegen.** -/
theorem Gratieverzoek.tweedeKeer (g : Gratieverzoek) (h : g.eerderBeslist = true) : g.schortOp = false := by simp [Gratieverzoek.schortOp, h]

/-- Bij zes maanden wacht de cel op het besluit, bij zeven maanden niet. -/
example : ({ object := .vrijheidsstraf (maand 6), tenuitvoerleggingBegonnen := false } : Gratieverzoek).schortOp = true ∧
    ({ object := .vrijheidsstraf (maand 7), tenuitvoerleggingBegonnen := false } : Gratieverzoek).schortOp = false := by decide

/-- Art. 6:7:4: de opschorting gaat in als de veroordeelde de mededeling kent; de minister kan ook zonder wettelijke plicht opschorten bij een vrijheidsstraf,
tbs met verpleging of ISD. -/
@[artikel "6:7:4" 1, artikel "6:7:4" 2, artikel "6:7:4" 3, artikel "6:7:4" 4]
def art6_7_4_opgeschort (g : Gratieverzoek) (ministerBepaalt : Bool) (mededelingBekend : Option Dag) (nu : Dag) : Bool :=
  (g.schortOp || ministerBepaalt) && mededelingBekend.any fun m => decide (m ≤ nu)

/-- Art. 6:7:5: een verzoek van een derde vraagt instemming van de veroordeelde, behalve een ambtshalve verzoek van het openbaar ministerie. -/
@[artikel "6:7:5"]
def art6_7_5_inBehandeling (doorVeroordeelde doorOpenbaarMinisterie instemming : Bool) : Bool := doorVeroordeelde || doorOpenbaarMinisterie || instemming

/-- Art. 6:7:6–6:7:8: een verzoek over een andere maatregel gaat naar wie die kan beëindigen; na gratie gaan geld en voorwerpen terug. -/
@[artikel "6:7:6", artikel "6:7:7" 1, artikel "6:7:7" 2, artikel "6:7:8"]
def art6_7_6_doorsturen (o : Gratieobject) : Bool := o == .schadevergoedingsmaatregel || o == .andereMaatregel

end Wetgeving.WetboekVanStrafvordering
