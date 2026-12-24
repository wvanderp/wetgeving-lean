import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Gemeenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging

/-!
# Burgerlijk Wetboek Boek 3, titel 7, afdeling 3: nietige en vernietigbare verdelingen (art. 3:195–3:200)

Bron: BWBR0005291, toestand 25 juni 2023 (`BWBR0005291_2023-06-25_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0005291/2024-02-09>

Naast de gewone gronden (`Vernietigingsgrond`) kent een verdeling een eigen grond: benadeling voor meer dan een kwart (art. 3:196). De termijnen wijken af van art. 3:52.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Niet iedereen deed mee (art. 3:195) -/

/-- Art. 3:195 lid 1: de geldigheid van een verdeling waaraan wel of niet iedereen meedeed wiens medewerking nodig was. -/
@[artikel "3:195" 1]
def art3_195_geldigheid (allenDedenMee notarieel : Bool) : Geldigheid := if allenDedenMee then .geldig else if notarieel then .vernietigbaar else .nietig

/-- **De notaris redt een verdeling waarbij een erfgenaam is vergeten**: die is dan niet nietig, maar moet binnen een jaar worden aangevochten. -/
theorem art3_195_vergeten : art3_195_geldigheid false false = .nietig ∧ art3_195_geldigheid false true = .vernietigbaar := ⟨rfl, rfl⟩

/-- Art. 3:195 lid 2: deed er iemand mee die geen deelgenoot was, of kreeg iemand te veel, dan is alleen het teveel terug te vorderen; de verdeling blijft staan. -/
@[artikel "3:195" 2]
def art3_195_lid2_terug (gekregen toekomend : Nat) : Nat := gekregen - toekomend

/-! ## Benadeling voor meer dan een kwart (art. 3:196 en 3:197) -/

/-- Wat een deelgenoot kreeg en waar hij recht op had, naar de waarde op het tijdstip van de verdeling; onverdeelde goederen tellen niet mee (art. 3:196 lid 3). -/
@[artikel "3:196" 1, artikel "3:196" 3, artikel "3:196" 4]
structure Toedeling where
  toekomend : Nat
  gekregen : Nat
  /-- Hij dwaalde over de waarde: `some false` als bewezen is dat hij die kende; `none` als niets is bewezen. -/
  gedwaald : Option Bool := none
  /-- Lid 4: hij aanvaardde de toedeling te zijnen bate of schade. -/
  teBateOfSchade : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:196 lid 1: voor meer dan een vierde benadeeld. -/
@[artikel "3:196" 1, artikel "3:196" 3]
def Toedeling.benadeeld (t : Toedeling) : Bool := decide (t.toekomend < 4 * (t.toekomend - t.gekregen))

/-- Art. 3:196: vernietigbaar wegens benadeling. Staat de benadeling vast, dan wordt dwaling vermoed (lid 2). -/
@[artikel "3:196" 1, artikel "3:196" 2, artikel "3:196" 4]
def Toedeling.vernietigbaar (t : Toedeling) : Bool := t.benadeeld && t.gedwaald.getD true && !t.teBateOfSchade

/-- **Precies een kwart te weinig is niet genoeg.** Wie € 75.000 krijgt in plaats van € 100.000 zit eraan vast; bij een euro minder niet. -/
theorem art3_196_grens : Toedeling.vernietigbaar { toekomend := 100000, gekregen := 75000 } = false ∧ Toedeling.vernietigbaar { toekomend := 100000, gekregen := 74999 } = true := by decide

/-- **Wie wist dat hij te weinig kreeg, kan later niet terug.** Het gaat om dwaling, niet om de oneerlijke uitkomst. -/
theorem art3_196_wist (a b : Nat) (s : Bool) : Toedeling.vernietigbaar { toekomend := a, gekregen := b, gedwaald := some false, teBateOfSchade := s } = false := by simp [Toedeling.vernietigbaar]

/-- Art. 3:197: de anderen kunnen vernietiging voorkomen door alles bij te leggen wat aan het aandeel ontbrak, in geld of in natura. -/
@[artikel "3:197"]
def Toedeling.bijTeLeggen (t : Toedeling) : Nat := t.toekomend - t.gekregen

/-- **Bijleggen tot net onder de grens van een kwart is niet genoeg**: art. 3:197 vraagt het hele tekort. Daarna is er geen benadeling meer over. -/
theorem art3_197_heleTekort (t : Toedeling) : { t with gekregen := t.gekregen + t.bijTeLeggen }.benadeeld = false := by
  apply decide_eq_false
  show ¬ t.toekomend < 4 * (t.toekomend - (t.gekregen + (t.toekomend - t.gekregen)))
  omega

/-! ## Termijnen en de rechter (art. 3:198–3:200) -/

/-- Art. 3:200: de vordering tot vernietiging vervalt drie jaar na de verdeling. Art. 3:195 lid 1: wie is overgeslagen heeft bovendien maar een jaar nadat hij ervan hoorde. Een vervaltermijn wordt niet gestuit of verlengd. Het jaar van art. 3:195 is een verjaring en kan wel worden gestuit (art. 3:316); hier is het zonder stuiting. -/
@[artikel "3:195" 1, artikel "3:200"]
def vernietigingVerdelingLaatsteDag (verdeling : Dag) (overgeslagenEnBekendSinds : Option Dag := none) : Dag :=
  let uiterst := jarenLater verdeling 3
  overgeslagenEnBekendSinds.elim uiterst fun b => min uiterst (jarenLater b 1)

/-- **Wie na drie jaar hoort dat hij is overgeslagen, is te laat.** Bij andere vernietigingsgronden begint de termijn pas als men het weet (art. 3:52), hier loopt hij door. Dat geldt alleen voor een notariële akte: zonder akte is de verdeling nietig, en daarvoor staat geen termijn. -/
theorem art3_200_teLaat (v b : Dag) : vernietigingVerdelingLaatsteDag v (some b) ≤ jarenLater v 3 := by simpa [vernietigingVerdelingLaatsteDag] using Nat.min_le_left _ _

/-- Vergelijk met bedrog bij een koop dat pas na vier jaar uitkomt: daar is nog drie jaar tijd. -/
theorem art3_200_tegenover52 : vernietigingVerdelingLaatsteDag (Datum.nr ⟨2020, 2, 1⟩) < Datum.nr ⟨2024, 2, 9⟩ ∧
    (Vernietigingsgrond.bedrogDwalingOfBenadeling (some (Datum.nr ⟨2024, 2, 1⟩))).laatsteDag = some (Datum.nr ⟨2027, 2, 1⟩) := by decide +kernel

/-- Art. 3:198: in plaats van te vernietigen kan de rechter de verdeling wijzigen, als een partij dat verlangt. Art. 3:53 en 3:54 blijven gelden. -/
@[artikel "3:198"]
def art3_198_kanWijzigen (beroepOpVernietigbaarheid partijVerlangt : Bool) : Bool := beroepOpVernietigbaarheid && partijVerlangt

/-- Gronden buiten dwaling over de waarde (art. 3:199): art. 6:228–6:230, de gewone dwaling, gelden voor een verdeling niet. -/
@[artikel "3:199"]
def art3_199_gewoneDwalingGeldt (isVerdeling : Bool) : Bool := !isVerdeling

/-- **Dwalen over iets anders dan de waarde helpt bij een verdeling niet**, zoals over de staat van het dak, tenzij dat de waarde meer dan een kwart scheelt. -/
theorem art3_199_dwaling (v : Verdelingshandeling) (h : v.isVerdeling = true) : art3_199_gewoneDwalingGeldt v.isVerdeling = false := by simp [art3_199_gewoneDwalingGeldt, h]

end Wetgeving.BurgerlijkWetboek
