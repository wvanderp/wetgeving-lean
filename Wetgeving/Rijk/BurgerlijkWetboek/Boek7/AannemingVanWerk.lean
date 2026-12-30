import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnverschuldigdeBetaling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten

/-!
# Burgerlijk Wetboek Boek 7, titel 12: aanneming van werk, voor zover de koop ernaar verwijst (art. 7:750, 7:767 en 7:768)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Alleen wat art. 7:5 lid 4 en 7:8 nodig hebben. De rest van titel 12 is nog niet uitgewerkt. Bedragen in centen; een percentage is naar beneden afgerond.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-- Art. 7:750 lid 1: aanneming van werk: buiten dienstbetrekking een werk van stoffelijke aard tot stand brengen tegen een prijs in geld. -/
@[artikel "7:750" 1]
def art7_750_aanneming (c : Contract) : Bool := match c.prestatie with
  | .werk .stoffelijkWerk inDienst _ => !inDienst && c.tegenprestatie == .geld
  | _ => false

/-- Art. 7:750 lid 2: geldt titel 12? Ook als de tegenprestatie niet (geheel) geld is, voor zover haar aard zich niet verzet. Leeskeuze: "bestaat … niet" ziet ook op werk om niet. -/
@[artikel "7:750" 1, artikel "7:750" 2]
def art7_750_titelGeldt (c : Contract) (aardVerzet : Bool) : Bool := match c.prestatie with
  | .werk .stoffelijkWerk inDienst _ => !inDienst && (c.tegenprestatie == .geld || !aardVerzet)
  | _ => false

/-- **De metselaar in loondienst is geen aannemer, en aanneming is nooit opdracht of koop.** -/
theorem art7_750_metselaar (z v : Bool) (c : Contract) : art7_750_aanneming ⟨.werk .stoffelijkWerk false z, .geld⟩ = true ∧ art7_750_aanneming ⟨.werk .stoffelijkWerk true z, .geld⟩ = false ∧
    art7_750_aanneming ⟨.werk .stoffelijkWerk false z, .anders⟩ = false ∧ art7_750_titelGeldt ⟨.werk .stoffelijkWerk false z, .anders⟩ v = !v ∧ art7_750_titelGeldt ⟨.werk .stoffelijkWerk true z, .geld⟩ v = false ∧ art7_750_titelGeldt ⟨.werk .stoffelijkWerk false z, .geld⟩ v = true ∧ art7_750_titelGeldt ⟨.werk .dienst false z, .geld⟩ v = false ∧ (art7_750_aanneming c = true → art7_400_opdracht c = false ∧ art7_1_koop c = false) := by
  refine ⟨rfl, rfl, rfl, by cases v <;> rfl, rfl, by cases v <;> rfl, rfl, fun h => ?_⟩
  obtain ⟨p, t⟩ := c
  cases p with
  | werk s d z => cases s <;> simp_all [art7_750_aanneming, art7_400_opdracht, art7_1_koop]
  | _ => simp_all [art7_750_aanneming]

/-- Art. 7:767 (en 7:26 lid 4): het hoogste bedrag dat als zekerheid in depot bij een notaris kan worden bedongen: 10% van de prijs. -/
@[artikel "7:767", artikel "7:26" 4]
def tienProcentDepot (prijs : Nat) : Nat := prijs / 10

/-- Art. 7:767: hoeveel de opdrachtgever hoogstens moet hebben betaald: ongeveer wat overeenstemt met de voortgang van de bouw of met de waarde van wat aan hem is overgedragen. -/
@[artikel "7:767"]
def art7_767_verplichtTot (voortgang waardeOvergedragen : Nat) : Nat := max voortgang waardeOvergedragen

/-- Art. 7:767, slot: het te veel betaalde geldt als onverschuldigd betaald en is dus terug te vorderen (art. 6:203). -/
@[artikel "7:767", artikel "7:26" 4]
def teVeelBetaald (betaald verplicht : Nat) : Option PrestatieZonderRechtsgrond := art6_203_terugvordering (decide (betaald ≤ verplicht)) (.geldsom (betaald - verplicht))

/-- **Wie de aannemer vooruitbetaalt, kan het meerdere terugvragen.** Is de bouw op € 100.000 en is er voor € 60.000 aan grond geleverd, dan was € 120.000 te veel. -/
theorem art7_767_vooruit (v w : Nat) : teVeelBetaald 12000000 (art7_767_verplichtTot 10000000 6000000) = some (.geldsom 2000000) ∧ teVeelBetaald 12000000 (art7_767_verplichtTot 6000000 10000000) = some (.geldsom 2000000) ∧
    teVeelBetaald v (art7_767_verplichtTot v w) = none ∧ tienProcentDepot 30000000 = 3000000 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  simp [teVeelBetaald, art7_767_verplichtTot, art6_203_terugvordering, Nat.le_max_left]

/-- Art. 7:768 lid 1: wat de opdrachtgever op de laatste termijnen mag inhouden en bij een notaris in depot storten: hoogstens 5% van de aanneemsom. -/
@[artikel "7:768" 1]
def art7_768_depot (aanneemsom laatsteTermijnen : Nat) : Nat := min laatsteTermijnen (aanneemsom * 5 / 100)

/-- Art. 7:768 lid 2: stelde de aannemer de opdrachtgever op tijd schriftelijk in de gelegenheid: niet eerder dan een maand en uiterlijk twee maanden na de oplevering? -/
@[artikel "7:768" 2]
def art7_768_lid2_tijdig (opgeleverd brief : Dag) (schriftelijk : Bool) : Bool := schriftelijk && decide (maandenLater opgeleverd 1 ≤ brief) && decide (brief ≤ maandenLater opgeleverd 2)

/-- Wat er met het depot gebeurde (art. 7:768 lid 3 en 4). -/
@[artikel "7:768" 3, artikel "7:768" 4]
structure Bouwdepot where
  bedrag : Nat
  opgeleverd : Dag
  /-- Lid 3: de notaris ontving het afschrift van lid 2. -/
  afschriftOntvangen : Bool := false
  /-- Lid 3: het bedrag dat volgens de opdrachtgever in depot moet blijven, omdat hij opschort (art. 6:262). -/
  gehandhaafd : Nat := 0
  /-- Lid 4: tot dit bedrag stemt de opdrachtgever in met uitbetaling. -/
  toestemming : Nat := 0
  gelijkwaardigeZekerheid : Bool := false
  /-- Lid 4: een bindende uitspraak dat het depot niet (langer) gerechtvaardigd is. -/
  uitspraakTegenDepot : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:768 lid 3 en 4: wat de notaris op dag `d` aan de aannemer uitbetaalt. -/
@[artikel "7:768" 3, artikel "7:768" 4]
def Bouwdepot.naarAannemer (b : Bouwdepot) (d : Dag) : Nat :=
  if b.gelijkwaardigeZekerheid || b.uitspraakTegenDepot then b.bedrag
  else max (min b.toestemming b.bedrag) (if b.afschriftOntvangen && decide (maandenLater b.opgeleverd 3 < d) then b.bedrag - b.gehandhaafd else 0)

/-- Art. 7:768 lid 5: schadevergoeding wegens een onterecht depot is de wettelijke rente (art. 6:119), maar over de eerste drie maanden na de oplevering niets. `van` en `tot`: het tijdvak waarover zij wordt gevraagd. -/
@[artikel "7:768" 5]
def art7_768_lid5_rente (voet : Dag → Nat) (depot : Nat) (opgeleverd van tot : Dag) : Nat :=
  let vanaf := max van (maandenLater opgeleverd 3 + 1)
  if tot ≤ vanaf then 0 else art6_119_rente voet depot vanaf tot

/-- **De laatste 5% mag drie maanden naar de notaris, en zonder brief van de aannemer langer.** Op een aanneemsom van € 300.000 is dat € 15.000. Opgeleverd op 2 maart 2026: de brief moet tussen 2 april en 2 mei komen, en vanaf 3 juni komt vrij wat de opdrachtgever niet tegenhoudt. -/
theorem art7_768_vijfProcent : let o := Datum.nr ⟨2026, 3, 2⟩; let b : Bouwdepot := { bedrag := 1500000, opgeleverd := o, afschriftOntvangen := true, gehandhaafd := 400000 }
    art7_768_depot 30000000 5000000 = 1500000 ∧ art7_768_depot 30000000 1000000 = 1000000 ∧
    [Datum.mk 2026 4 1, ⟨2026, 4, 2⟩, ⟨2026, 5, 2⟩, ⟨2026, 5, 3⟩].map (fun x => art7_768_lid2_tijdig o x.nr true) = [false, true, true, false] ∧ art7_768_lid2_tijdig o (Datum.nr ⟨2026, 4, 2⟩) false = false ∧
    b.naarAannemer (Datum.nr ⟨2026, 6, 2⟩) = 0 ∧ b.naarAannemer (Datum.nr ⟨2026, 6, 3⟩) = 1100000 ∧ { b with afschriftOntvangen := false }.naarAannemer (Datum.nr ⟨2027, 6, 3⟩) = 0 ∧
    { b with toestemming := 200000 }.naarAannemer o = 200000 ∧ { b with gelijkwaardigeZekerheid := true }.naarAannemer o = 1500000 ∧ { b with uitspraakTegenDepot := true }.naarAannemer o = 1500000 := by decide +kernel

/-- **Over de eerste drie maanden kost een onterecht depot de opdrachtgever niets**, ook niet als er geen enkel gebrek was. Bij een verzonnen rente van 4% kost € 15.000 over het jaar daarna € 600. -/
theorem art7_768_lid5_drieMaanden : let o := Datum.nr ⟨2026, 3, 2⟩; let voet : Dag → Nat := fun _ => 400
    art7_768_lid5_rente voet 1500000 o o (Datum.nr ⟨2026, 6, 3⟩) = 0 ∧ art7_768_lid5_rente voet 1500000 o o (Datum.nr ⟨2027, 6, 3⟩) = 60000 ∧
    art7_768_lid5_rente voet 1500000 o (Datum.nr ⟨2027, 6, 3⟩) (Datum.nr ⟨2028, 6, 3⟩) = 60000 := by decide +kernel

end Wetgeving.BurgerlijkWetboek
