import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Adoptie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Adoptie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Algemeen

/-!
# Burgerlijk Wetboek Boek 10, titel 6: de in Nederland uit te spreken adoptie (art. 10:103 t/m 10:107 en 10:112)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

Het Haags Adoptieverdrag 1993 en zijn uitvoeringswet hebben geen map. De Wet opneming buitenlandse kinderen ter adoptie heeft nog geen regels.
Art. 10:104 laat die regelingen onverlet.

Gekozen lezing: heeft het kind meer nationaliteiten en eist geen van die rechten toestemming, dan geldt het eerste (art. 10:105 lid 2), zoals bij
art. 10:95 lid 3.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 10:103: het verdrag dat de titel het Haags Adoptieverdrag 1993 noemt. -/
@[artikel "10:103"]
def art10_103_adoptieverdrag : String := "Haags Adoptieverdrag, 's-Gravenhage 29 mei 1993 (Trb. 1993, 97)"

/-- Art. 10:104: adoptie is de beslissing van een bevoegde autoriteit die familierechtelijke betrekkingen tot stand brengt tussen een minderjarig
kind en twee personen tezamen of een persoon alleen. -/
@[artikel "10:104"]
def art10_104_adoptie (bevoegdeAutoriteit kindMinderjarig : Bool) (adoptanten : Nat) : Bool :=
  bevoegdeAutoriteit && kindMinderjarig && (adoptanten == 1 || adoptanten == 2)

/-- **Drie adoptanten of een meerderjarig kind: geen adoptie in de zin van de titel.** -/
theorem art10_104_grenzen : art10_104_adoptie true true 1 = true ∧ art10_104_adoptie true true 2 = true ∧ art10_104_adoptie true true 3 = false ∧
    art10_104_adoptie true true 0 = false ∧ art10_104_adoptie true false 2 = false ∧ art10_104_adoptie false true 2 = false := by decide

/-- Art. 10:105 lid 1: op een in Nederland uit te spreken adoptie is Nederlands recht van toepassing, dus de voorwaarden van art. 1:227 en 1:228
(`Adoptieverzoek.toewijsbaar`). -/
@[artikel "10:105" 1]
def art10_105_lid1_toewijsbaar (a : Adoptieverzoek) : Bool := a.toewijsbaar

/-- **Het recht van het kind opent geen weg die Boek 1 niet biedt:** een belemmering houdt de adoptie tegen. -/
theorem art10_105_lid1_boek1 (a : Adoptieverzoek) (h : a.belemmeringen ≠ []) : art10_105_lid1_toewijsbaar a = false := by
  simp [art10_105_lid1_toewijsbaar, Adoptieverzoek.toewijsbaar, h]

/-- Art. 10:105 lid 2 en 3: het recht van de toestemming, raadpleging of voorlichting van de ouders en anderen. Is het kind (ook) Nederlander:
Nederlands recht. Anders een nationaal recht dat haar eist (`eist`); kent dat recht de adoptie niet (`kent`), dan Nederlands recht. -/
@[artikel "10:105" 2, artikel "10:105" 3]
def art10_105_toestemmingsrecht (kind : Nationaliteiten) (eist kent : Staat → Bool) : Option Staat :=
  if kind.staten.contains nederland then some nederland
  else (kind.staten.find? eist <|> kind.staten.head?).map fun s => if kent s then s else nederland

/-- **Een Nederlandse nationaliteit gaat voor, en een recht zonder adoptie wijkt voor het Nederlandse.** -/
theorem art10_105_lid2_volgorde :
    let k : Nationaliteiten := { staten := ["A", "B"] }
    art10_105_toestemmingsrecht { staten := ["A", nederland] } (· == "A") (fun _ => true) = some nederland ∧
    art10_105_toestemmingsrecht k (· == "B") (fun _ => true) = some "B" ∧ art10_105_toestemmingsrecht k (fun _ => false) (fun _ => true) = some "A" ∧
    art10_105_toestemmingsrecht k (· == "B") (· == "A") = some nederland := by decide

/-- Art. 10:105 lid 3, tweede zin: het recht van lid 3 bepaalt of de rechter de ontbrekende toestemming kan vervangen. -/
@[artikel "10:105" 3]
def art10_105_lid3_vervangbaar (kind : Nationaliteiten) (eist kent : Staat → Bool) (kanVervangen : Staat → Bool) : Bool :=
  (art10_105_toestemmingsrecht kind eist kent).any kanVervangen

theorem art10_105_lid3 : art10_105_lid3_vervangbaar { staten := ["A"] } (fun _ => true) (fun _ => false) (· == nederland) = true ∧
    art10_105_lid3_vervangbaar { staten := ["A"] } (fun _ => true) (fun _ => true) (· == nederland) = false ∧
    art10_105_lid3_vervangbaar { staten := [] } (fun _ => true) (fun _ => true) (fun _ => true) = false := by decide

/-- Art. 10:105 lid 4: de herroeping van een hier uitgesproken adoptie volgt Nederlands recht (art. 1:231). -/
@[artikel "10:105" 4]
def art10_105_lid4_herroepbaar (doorGeadopteerde : Bool) (meerderjarigOp verzoek : Datum) (kennelijkBelang rechterOvertuigd : Bool) : Bool :=
  art1_231_herroepbaar doorGeadopteerde meerderjarigOp verzoek kennelijkBelang rechterOvertuigd

/-- **Alleen de geadopteerde kan herroepen,** welk recht zijn nationaliteit ook geeft. -/
theorem art10_105_lid4_geadopteerde (m v : Datum) (k r : Bool) : art10_105_lid4_herroepbaar false m v k r = false := by
  simp [art10_105_lid4_herroepbaar, art1_231_herroepbaar]

/-- Art. 10:106: het ontstaan en verbreken van banden door een hier uitgesproken adoptie volgt Nederlands recht: de stamboom van art. 1:229. -/
@[artikel "10:106"]
def art10_106_stamboom (s : Stamboom) (kind : Nat) (adoptanten : List Nat) (blijvendeOuder : Option Nat) (nietVanNature : List Nat) : Stamboom :=
  s.naAdoptie kind adoptanten blijvendeOuder nietVanNature

/-- **Na een Nederlandse adoptie is de uitkomst die van Boek 1, ook als het recht van het kind de oude banden in stand zou laten.** -/
theorem art10_106_boek1 (s : Stamboom) (kind : Nat) (ad : List Nat) (b : Option Nat) (n : List Nat) :
    art10_106_stamboom s kind ad b n = s.naAdoptie kind ad b n := rfl

/-- Art. 10:107: de afdeling over erkenning geldt alleen voor adopties waarop het Haags Adoptieverdrag niet van toepassing is. `verdragen`: de
verdragen die op de adoptie van toepassing zijn. -/
@[artikel "10:107"]
def art10_107_afdelingGeldt (verdragen : List String) : Bool := !verdragen.contains art10_103_adoptieverdrag

/-- Art. 10:107 met 10:108 en 10:109: valt de adoptie onder het verdrag, dan beslist het verdrag (`volgensVerdrag`), anders deze afdeling. -/
@[artikel "10:107"]
def art10_107_erkend (verdragen : List String) (volgensVerdrag : Bool) (a : Adoptiebeslissing) : Bool :=
  if art10_107_afdelingGeldt verdragen then a.erkend else volgensVerdrag

/-- **Een verdragsadoptie hoeft niet door de toets van art. 10:109,** en een andere wel. -/
theorem art10_107_verdrag (a : Adoptiebeslissing) (v : Bool) :
    art10_107_erkend [art10_103_adoptieverdrag] v a = v ∧ art10_107_erkend [] v a = a.erkend := by
  simp [art10_107_erkend, art10_107_afdelingGeldt]

/-- Art. 10:112: de titel geldt voor verzoeken die vanaf 1 januari 2004 in Nederland zijn ingediend en de erkenning van adopties die vanaf die dag
buitenslands tot stand kwamen. `dag`: de dag van indienen of tot stand komen. -/
@[artikel "10:112"]
def art10_112_geldt (dag : Datum) : Bool := decide ((⟨2004, 1, 1⟩ : Datum).nr ≤ dag.nr)

/-- 1 januari 2004 telt mee. -/
theorem art10_112_grens : art10_112_geldt ⟨2003, 12, 31⟩ = false ∧ art10_112_geldt ⟨2004, 1, 1⟩ = true := by decide

end Wetgeving.BurgerlijkWetboek
