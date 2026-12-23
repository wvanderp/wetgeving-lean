import Basis.Verwijzing
import Wetgeving.Rijk.WetLuchtvaart.H01.Luchtvaartuig

/-!
# Regeling kabelvliegers en kleine ballons, art. 1, 1b, 3 en 4

Bron: BWBR0007094, toestand 12 december 2014 (`BWBR0007094_2014-12-12_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0007094/2024-02-09>

De regeling (op grond van het Besluit luchtverkeer 2014) stelt regels voor het oplaten van kleine
vrije ballons, waaronder "sfeerballons". Zij is van belang voor de uitleg van APV 4:9b lid 3:
art. 1b lid 2 behandelt de ballon als luchtvaartuig ("In alle overige gevallen dat twee
luchtvaartuigen kruisen").
-/

namespace Wetgeving.RegelingKabelvliegersEnKleineBallons

/-- Maten in centimeter, inhoud in kubieke decimeter (liter), in geheel gevulde toestand. -/
structure Ballon where
  diameterCm : Nat
  inhoudLiter : Nat
  hoogteCm : Nat
  breedteCm : Nat
  verbondenMetAardoppervlak : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1: diameter van ten hoogste 2 m of inhoud van ten hoogste 4 m³. -/
@[artikel "1"]
def art1_klein (b : Ballon) : Bool := decide (b.diameterCm ≤ 200) || decide (b.inhoudLiter ≤ 4000)

/-- Art. 1: kleine vrije ballon. -/
@[artikel "1"]
def art1_kleineVrijeBallon (b : Ballon) : Bool := !b.verbondenMetAardoppervlak && art1_klein b

/-- Art. 1: sfeerballon: een kleine vrije ballon met een hoogte of breedte van ten hoogste
75 cm. -/
@[artikel "1"]
def art1_sfeerballon (b : Ballon) : Bool :=
  art1_kleineVrijeBallon b && (decide (b.hoogteCm ≤ 75) || decide (b.breedteCm ≤ 75))

/-- Art. 3 lid 2–4 en art. 4 lid 1: voor het oplaten bij een luchthaven of zweefvliegterrein
gelden toestemming, kennisgeving of overleg; voor sfeerballons pas vanaf 1000 tegelijk. -/
@[artikel "3"]
def art3_art4_procedureGeldt (b : Ballon) (aantal : Nat) : Bool :=
  art1_kleineVrijeBallon b && (!art1_sfeerballon b || decide (1000 ≤ aantal))

/-- Art. 4 lid 3: sfeerballons bevatten geen metalen voorwerpen of onderdelen. -/
@[artikel "4" 3]
def art4_lid3_verboden (b : Ballon) (metaal : Bool) : Bool := art1_sfeerballon b && metaal

/-- De uitleg die art. 1b lid 2 aan de ballon geeft: een toestel met opwaartse kracht, dus een
luchtvaartuig in de zin van de wet. -/
@[artikel "1b"]
def art1b_alsLuchtvaartuig (_ : Ballon) : WetLuchtvaart.Voorwerp := ⟨true, .opwaarts⟩

/-- In de uitleg van deze regeling is elke ballon die opstijgt een luchtvaartuig. De uitzondering
van APV 4:9b lid 3 zou dan het hele verbod van lid 1 opheffen. -/
theorem art1b_ballonIsLuchtvaartuig (b : Ballon) :
    WetLuchtvaart.art1_1_luchtvaartuig (art1b_alsLuchtvaartuig b) = true := rfl

/-- Een feestballon van 30 cm is een sfeerballon; het oplaten van minder dan 1000 stuks vraagt
geen procedure. -/
example :
    let b : Ballon := { diameterCm := 30, inhoudLiter := 14, hoogteCm := 35, breedteCm := 30 }
    art1_sfeerballon b = true ∧ art3_art4_procedureGeldt b 100 = false := by decide

end Wetgeving.RegelingKabelvliegersEnKleineBallons
