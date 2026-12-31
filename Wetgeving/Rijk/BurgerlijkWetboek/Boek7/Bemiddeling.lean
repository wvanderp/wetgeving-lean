import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Lastgeving

/-!
# Burgerlijk Wetboek Boek 7, titel 7, afdeling 3: de bemiddelingsovereenkomst (art. 7:425 tot en met 7:427)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De bemiddelingsovereenkomst is een overeenkomst van opdracht (art. 7:425, met art. 7:400 lid 1 uit `Overeenkomsten.lean`). De tussenpersoon
heeft recht op loon zodra zijn bemiddeling tot een overeenkomst heeft geleid (art. 7:426 lid 1). Art. 7:427 past de regels van de lastgeving
over toestemming, loon en belangenconflict (art. 7:417 lid 1 tot en met 4 en art. 7:418, uit `Lastgeving.lean`) toe op de tussenpersoon.

Open normen ("tussenpersoon", "bemiddeling", "tot stand gekomen", "niet aan hem toe te rekenen", "gelijkgesteld", "nauwkeurig") zijn invoer.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De bemiddelingsovereenkomst (art. 7:425) -/

/-- Art. 7:425: de bemiddelingsovereenkomst is de overeenkomst van opdracht waarbij de opdrachtnemer zich "tegen loon als tussenpersoon" verbindt
bij het tot stand brengen van een of meer overeenkomsten tussen de opdrachtgever en derden. `tussenpersoonBijTotstandkoming`: die werkzaamheid
is de inhoud van de prestatie (invoer; de `Prestatie` zegt het niet). "Tegen loon": de tegenprestatie is niet `geen`. -/
@[artikel "7:425"]
def art7_425_bemiddeling (c : Contract) (tussenpersoonBijTotstandkoming : Bool) : Bool :=
  art7_400_opdracht c && c.tegenprestatie != .geen && tussenpersoonBijTotstandkoming

/-- **Een bemiddelingsovereenkomst is altijd een opdracht; zonder loon is het geen bemiddelingsovereenkomst.** -/
theorem art7_425_is_opdracht (c : Contract) (t : Bool) (h : art7_425_bemiddeling c t = true) : art7_400_opdracht c = true := by
  simp only [art7_425_bemiddeling, Bool.and_eq_true] at h
  exact h.1.1

/-- **Bemiddelen tegen loon is een bemiddelingsovereenkomst; zonder loon, of in dienst voor zekere tijd tegen loon, niet.** Die laatste is een
arbeidsovereenkomst (art. 7:610 lid 1). -/
theorem art7_425_voorbeelden : art7_425_bemiddeling ⟨.werk .dienst false false, .geld⟩ true = true ∧
    art7_425_bemiddeling ⟨.werk .dienst false false, .geen⟩ true = false ∧
    art7_425_bemiddeling ⟨.werk .dienst true true, .geld⟩ true = false ∧
    art7_610_arbeidsovereenkomst ⟨.werk .dienst true true, .geld⟩ = true ∧
    art7_425_bemiddeling ⟨.werk .dienst false false, .geld⟩ false = false := by decide

/-! ## Loon en de uitvoering van de bemiddelde overeenkomst (art. 7:426) -/

/-- Art. 7:426 lid 1: de tussenpersoon heeft recht op loon zodra door zijn bemiddeling de overeenkomst tussen de opdrachtgever en de derde tot
stand is gekomen. `bemiddelingsovereenkomst`: de overeenkomst is er een als bedoeld in art. 7:425. -/
@[artikel "7:426" 1]
def art7_426_lid1_loonRecht (bemiddelingsovereenkomst totStandDoorBemiddeling : Bool) : Bool :=
  bemiddelingsovereenkomst && totStandDoorBemiddeling

/-- Art. 7:426 lid 2: is het recht op loon afhankelijk gesteld van de uitvoering van de bemiddelde overeenkomst en wordt die niet uitgevoerd, dan
is de opdrachtgever het loon toch verschuldigd, tenzij de niet-uitvoering niet aan hem kan worden toegerekend. Het resultaat is `true` als het
loon er zo is. Zonder afhankelijkheid, of bij uitvoering, zegt lid 2 niets; dat is lid 1. -/
@[artikel "7:426" 2]
def art7_426_lid2_loonBijNietUitvoering (loonAfhankelijkVanUitvoering nietUitgevoerd toerekenbaarAanOpdrachtgever : Bool) : Bool :=
  loonAfhankelijkVanUitvoering && nietUitgevoerd && toerekenbaarAanOpdrachtgever

/-- **Zonder loon bij de bemiddeling geen loonrecht, en bij niet-uitvoering blijft het loon alleen staan als de opdrachtgever de schuld heeft.** -/
theorem art7_426_voorbeelden : art7_426_lid1_loonRecht (art7_425_bemiddeling ⟨.werk .dienst false false, .geen⟩ true) true = false ∧
    art7_426_lid1_loonRecht (art7_425_bemiddeling ⟨.werk .dienst false false, .geld⟩ true) true = true ∧
    art7_426_lid2_loonBijNietUitvoering true true true = true ∧ art7_426_lid2_loonBijNietUitvoering true true false = false ∧
    art7_426_lid2_loonBijNietUitvoering true false true = false ∧ art7_426_lid2_loonBijNietUitvoering false true true = false := by decide

/-! ## De regels van de lastgeving voor de tussenpersoon (art. 7:427) -/

/-- Art. 7:427, met art. 7:417 lid 1 en lid 3: de artikelen 417 en 418 gelden voor een overeenkomst waarbij een partij verplicht of bevoegd is als
tussenpersoon werkzaam te zijn (art. 7:425). Een tussenpersoon die tevens voor de wederpartij werkt, geldt als wederpartij; in art. 7:417 lid 1 is
hij dan "tevens lasthebber van de wederpartij". `tussenpersoonRelatie`: de verplichting of bevoegdheid; of hij loon heeft, doet er niet toe (de
tweede zin van art. 7:427 is "mede ... indien de tussenpersoon geen recht op loon heeft"). Het resultaat is `true` als hij in strijd met 417 lid 1 handelt. -/
@[artikel "7:427"]
def art7_427_417_inStrijd (tussenpersoonRelatie werktVoorWederpartij inhoudNauwkeurig : Bool) : Bool :=
  tussenpersoonRelatie && !art7_417_lid1_tweeLastgevers werktVoorWederpartij inhoudNauwkeurig

/-- Art. 7:427, met art. 7:418 lid 1 en 2: de meldplicht bij een eigen belang geldt voor de tussenpersoon, buiten de gevallen van 7:416 en 7:417;
een tussenpersoon die voor de wederpartij werkt, valt onder 7:417. `gemeld`: de opdrachtgever is ingelicht. Het resultaat is `true` als de
tussenpersoon zijn recht op loon verliest (art. 7:418 lid 2). -/
@[artikel "7:427"]
def art7_427_418_geenLoon (tussenpersoonRelatie werktVoorWederpartij belangBijTotstandkoming inhoudNauwkeurig gemeld : Bool) : Bool :=
  tussenpersoonRelatie &&
    art7_418_lid2_geenLoon (art7_418_lid1_meldplicht belangBijTotstandkoming werktVoorWederpartij inhoudNauwkeurig) gemeld

/-- Art. 7:427, met art. 7:417 lid 2: de toestemming van een consument-opdrachtgever is nodig voor de tussenpersoon die tevens voor de wederpartij
werkt. `opdrachtgeverConsument`: de opdrachtgever is een natuurlijk persoon als bedoeld in art. 7:408 lid 3. Het resultaat is `true` als de regel
is nageleefd (zonder tussenpersoonsrelatie of zonder dubbel werk is er niets te toetsen). -/
@[artikel "7:427"]
def art7_427_417lid2_toestemming (tussenpersoonRelatie werktVoorWederpartij opdrachtgeverConsument schriftelijkeToestemming : Bool) : Bool :=
  !tussenpersoonRelatie || art7_417_lid2_toestemming werktVoorWederpartij opdrachtgeverConsument schriftelijkeToestemming

/-- Art. 7:427, met art. 7:417 lid 4: gaat de tussenpersoon over de koop, verkoop, huur of verhuur van een onroerende zaak, en is de opdrachtgever
een consument die zelf de koper of huurder is, dan heeft hij geen recht op loon jegens die koper of huurder. `opdrachtgeverConsument` en
`opdrachtgeverIsKoperOfHuurder` zijn de twee feiten; een consument-verkoper valt er dus niet onder. Lezing zoals bij 7:417 lid 4: de consument-lastgever
is de koper of huurder. Het resultaat is `true` als de tussenpersoon zijn loon verliest. -/
@[artikel "7:427"]
def art7_427_417lid4_geenLoon (tussenpersoonRelatie opdrachtgeverConsument opdrachtgeverIsKoperOfHuurder onroerendeKoopOfHuur : Bool) : Bool :=
  tussenpersoonRelatie && art7_417_lid4_geenLoon (opdrachtgeverConsument && opdrachtgeverIsKoperOfHuurder) onroerendeKoopOfHuur

/-- **Een tussenpersoon die voor de wederpartij werkt en niet nauwkeurig optreedt, verliest zijn loon (417 lid 3); een nauwkeurige inhoud niet.** Een
tussenpersoon met een eigen belang die niet meldt, verliest zijn loon (418 lid 2), en niet wanneer hij meldt of voor de wederpartij werkt. Zonder
tussenpersoonsrelatie gebeurt niets. -/
theorem art7_427_voorbeelden : art7_427_417_inStrijd true true false = true ∧ art7_427_417_inStrijd true true true = false ∧
    art7_427_417_inStrijd true false false = false ∧ art7_427_417_inStrijd false true false = false ∧
    art7_417_lid3_loon (art7_427_417_inStrijd true true false) 100000 = 0 ∧
    art7_417_lid3_loon (art7_427_417_inStrijd true false false) 100000 = 100000 ∧
    art7_427_418_geenLoon true false true false false = true ∧ art7_427_418_geenLoon true false true false true = false ∧
    art7_427_418_geenLoon true true true false false = false ∧ art7_427_418_geenLoon false false true false false = false := by decide

/-- **Een tussenpersoon die voor de wederpartij werkt, heeft de toestemming van een consument-opdrachtgever nodig (417 lid 2); zonder die toestemming
is zijn loon nul (417 lid 3). Is de opdrachtgever een consument die de koper of huurder is, en gaat het om een onroerende koop of huur, dan heeft hij
geen loon (417 lid 4). Dat geldt voor elke combinatie van de feiten.** -/
theorem art7_427_417_lid2_lid4 :
    (∀ w c s : Bool, art7_427_417lid2_toestemming true w c s = false ↔ (w = true ∧ c = true ∧ s = false)) ∧
    (∀ w c s : Bool, art7_427_417lid2_toestemming false w c s = true) ∧
    (∀ c k o : Bool, art7_427_417lid4_geenLoon true c k o = true ↔ (c = true ∧ k = true ∧ o = true)) ∧
    (∀ c k o : Bool, art7_427_417lid4_geenLoon false c k o = false) ∧
    (∀ c k o : Bool, art7_427_417lid4_geenLoon true c k o = art7_417_lid4_geenLoon (c && k) o) := by decide

/-- **Zonder de toestemming van 417 lid 2 is het loon nul, bij elk bedrag en elke combinatie van de feiten.** -/
theorem art7_427_toestemming_verlies (loon : Nat) : ∀ t w c s : Bool,
    art7_427_417lid2_toestemming t w c s = false → art7_417_lid3_loon (!art7_427_417lid2_toestemming t w c s) loon = 0 := by
  intro t w c s h
  rw [h]
  simp [art7_417_lid3_loon]

end Wetgeving.BurgerlijkWetboek
