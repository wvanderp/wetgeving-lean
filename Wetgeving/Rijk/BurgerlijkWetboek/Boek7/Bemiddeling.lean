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

/-- **Bemiddelen tegen loon is een bemiddelingsovereenkomst; zonder loon, of in dienst tegen loon voor bepaalde of onbepaalde tijd, niet.** Die laatste is
een arbeidsovereenkomst (art. 7:610 lid 1). -/
theorem art7_425_voorbeelden : art7_425_bemiddeling ⟨.werk .dienst false .geen, .geld⟩ true = true ∧
    art7_425_bemiddeling ⟨.werk .dienst false .geen, .geen⟩ true = false ∧
    art7_425_bemiddeling ⟨.werk .dienst true .bepaald, .geld⟩ true = false ∧
    art7_610_arbeidsovereenkomst ⟨.werk .dienst true .bepaald, .geld⟩ = true ∧
    art7_425_bemiddeling ⟨.werk .dienst true .onbepaald, .geld⟩ true = false ∧
    art7_425_bemiddeling ⟨.werk .dienst false .geen, .geld⟩ false = false := by decide

/-! ## Loon en de uitvoering van de bemiddelde overeenkomst (art. 7:426) -/

/-- Hoe het met de bemiddelde overeenkomst afloopt (art. 7:426 lid 2). -/
@[artikel "7:426" 2]
inductive Uitvoering426 where
  | uitgevoerd
  /-- Nog niet uitgevoerd, en dat kan nog. -/
  | nogNiet
  /-- Zij wordt niet uitgevoerd. `toerekenbaar`: dat kan de opdrachtgever worden toegerekend. -/
  | nietUitgevoerd (toerekenbaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:426 lid 1 en 2: heeft de tussenpersoon recht op loon? Zodra door zijn bemiddeling de overeenkomst tussen de opdrachtgever en de derde tot stand is gekomen (lid 1). Hangt het loon af van de uitvoering
(`uitvoering` is dan niet `none`), dan is het verschuldigd als de overeenkomst is uitgevoerd, en ook als zij niet wordt uitgevoerd, tenzij dat de opdrachtgever niet kan worden toegerekend (lid 2).
`bemiddelingsovereenkomst`: zie art. 7:425. -/
@[artikel "7:426" 1, artikel "7:426" 2]
def art7_426_loon (bemiddelingsovereenkomst totStandDoorBemiddeling : Bool) (uitvoering : Option Uitvoering426) : Bool :=
  bemiddelingsovereenkomst && totStandDoorBemiddeling && match uitvoering with
    | none | some .uitgevoerd => true
    | some .nogNiet => false
    | some (.nietUitgevoerd toerekenbaar) => toerekenbaar

/-- **Een makelaar heeft zijn loon verdiend zodra de koop is gesloten, ook als die later niet doorgaat.** Is het loon van de levering afhankelijk gemaakt, dan krijgt hij het ook als de levering door toedoen van zijn eigen
opdrachtgever niet doorgaat. Zonder afgesproken loon is er geen bemiddelingsovereenkomst en geen loon. -/
theorem art7_426_voorbeelden (t : Bool) (u : Option Uitvoering426) : let b := art7_425_bemiddeling ⟨.werk .dienst false .geen, .geld⟩ true
    art7_426_loon b true none = true ∧ art7_426_loon b false u = false ∧ art7_426_loon b true (some (.nietUitgevoerd t)) = t ∧ art7_426_loon b true (some .uitgevoerd) = true ∧
    art7_426_loon b true (some .nogNiet) = false ∧ art7_426_loon (art7_425_bemiddeling ⟨.werk .dienst false .geen, .geen⟩ true) true u = false := by
  refine ⟨by decide, by simp [art7_426_loon], ?_, by decide, by decide, ?_⟩
  · cases t <;> decide
  · have h : art7_425_bemiddeling ⟨.werk .dienst false .geen, .geen⟩ true = false := by decide
    simp [art7_426_loon, h]

/-! ## De regels van de lastgeving voor de tussenpersoon (art. 7:427) -/

/-- Art. 7:427, "met dien verstande dat met een tussenpersoon die tevens werkzaam is voor de wederpartij, gelijkgesteld is een tussenpersoon die zelf
als wederpartij optreedt": beide staan aan twee kanten, en voor beide gelden de regels van art. 7:417 voor een dubbele lasthebber. -/
@[artikel "7:427"]
def art7_427_tweeKanten (werktVoorWederpartij zelfWederpartij : Bool) : Bool := werktVoorWederpartij || zelfWederpartij

/-- Art. 7:427, met art. 7:417 lid 1 tot en met 3: de artikelen 417 en 418 gelden voor een overeenkomst waarbij een partij verplicht of bevoegd is als
tussenpersoon werkzaam te zijn (art. 7:425). `tweeKanten`: hij werkt ook voor de wederpartij of treedt zelf
als wederpartij op (`art7_427_tweeKanten`); in art. 7:417 lid 1 is hij dan "tevens lasthebber van de wederpartij". `tussenpersoonRelatie`: de verplichting of bevoegdheid; of hij loon heeft, doet er niet toe (de
tweede zin van art. 7:427 is "mede ... indien de tussenpersoon geen recht op loon heeft"). Het resultaat is `true` als hij in strijd met 417 lid 1 of 2 handelt; dan vervalt zijn loon (lid 3). -/
@[artikel "7:427"]
def art7_427_417_inStrijd (tussenpersoonRelatie tweeKanten inhoudNauwkeurig opdrachtgeverConsument schriftelijkeToestemming : Bool) : Bool :=
  tussenpersoonRelatie && art7_417_inStrijd tweeKanten inhoudNauwkeurig opdrachtgeverConsument schriftelijkeToestemming

/-- Art. 7:427, met art. 7:418 lid 1 en 2: de meldplicht bij een eigen belang geldt voor de tussenpersoon, buiten de gevallen van 7:416 en 7:417;
een tussenpersoon aan `tweeKanten` valt onder 7:417. `gemeld`: de opdrachtgever is ingelicht. Het resultaat is `true` als de
tussenpersoon zijn recht op loon verliest (art. 7:418 lid 2). -/
@[artikel "7:427"]
def art7_427_418_geenLoon (tussenpersoonRelatie tweeKanten belangBijTotstandkoming inhoudNauwkeurig gemeld : Bool) : Bool :=
  tussenpersoonRelatie &&
    art7_418_lid2_geenLoon (art7_418_lid1_meldplicht belangBijTotstandkoming tweeKanten inhoudNauwkeurig) gemeld

/-- Art. 7:427, met art. 7:417 lid 4: staat de tussenpersoon aan `tweeKanten`, gaat het over de koop, verkoop, huur of verhuur van een onroerende zaak,
en is een van beide opdrachtgevers consument, dan heeft hij geen recht op loon jegens de koper of huurder. Of die consument de koper of de verkoper is,
maakt niet uit. `opdrachtgeverIsKoperOfHuurder`: het gaat om het loon van deze opdrachtgever, en die koopt of huurt. Het resultaat is `true` als de
tussenpersoon dat loon verliest. -/
@[artikel "7:427"]
def art7_427_417lid4_geenLoon (tussenpersoonRelatie tweeKanten opdrachtgeverConsument wederpartijConsument opdrachtgeverIsKoperOfHuurder
    onroerendeKoopOfHuur : Bool) : Bool :=
  tussenpersoonRelatie && art7_417_lid4_geenLoon tweeKanten (opdrachtgeverConsument || wederpartijConsument) onroerendeKoopOfHuur opdrachtgeverIsKoperOfHuurder

/-- **Een tussenpersoon die zelf als wederpartij optreedt, wordt behandeld als een die voor de wederpartij werkt: staat de inhoud niet nauwkeurig vast,
dan handelt hij in strijd met 7:417 en is zijn loon nul.** -/
@[artikel "7:427", artikel "7:417" 3]
theorem art7_427_zelfWederpartij (loon : Nat) (c t : Bool) :
    art7_427_417_inStrijd true (art7_427_tweeKanten true false) false c t = art7_427_417_inStrijd true (art7_427_tweeKanten false true) false c t ∧
    art7_427_417_inStrijd true (art7_427_tweeKanten false false) false c t = false ∧
    art7_417_lid3_loon (art7_427_417_inStrijd true (art7_427_tweeKanten false true) false c t) loon = 0 := by
  cases c <;> cases t <;>
    simp [art7_417_lid3_loon, art7_427_417_inStrijd, art7_427_tweeKanten, art7_417_inStrijd, art7_417_lid1_tweeLastgevers, art7_417_lid2_toestemming]

/-- **Een tussenpersoon die voor beide kanten werkt, verliest zijn loon als de inhoud niet nauwkeurig vaststaat of een consument geen schriftelijke toestemming gaf (417 lid 1 tot en met 3).** Een
tussenpersoon met een eigen belang die niet meldt, verliest zijn loon (418 lid 2), en niet wanneer hij meldt. Werkt hij voor beide kanten, dan geldt 417 en niet 418. -/
theorem art7_427_voorbeelden : (∀ w n c s : Bool, art7_427_417_inStrijd true w n c s = true ↔ w = true ∧ (n = false ∨ (c = true ∧ s = false))) ∧
    (∀ w n c s : Bool, art7_427_417_inStrijd false w n c s = false) ∧
    art7_427_418_geenLoon true false true false false = true ∧ art7_427_418_geenLoon true false true false true = false ∧
    art7_427_418_geenLoon true true true false false = false ∧ art7_427_418_geenLoon false false true false false = false := by decide

/-- **Koopt of huurt de opdrachtgever een onroerende zaak, en is hij of de wederpartij consument, dan heeft de tussenpersoon aan twee kanten geen loon jegens hem (417 lid 4).** -/
theorem art7_427_417_lid4 :
    (∀ c w k o : Bool, art7_427_417lid4_geenLoon true true c w k o = true ↔ ((c = true ∨ w = true) ∧ k = true ∧ o = true)) ∧
    (∀ t c w k o : Bool, art7_427_417lid4_geenLoon false t c w k o = false) ∧
    (∀ t c w k o : Bool, art7_427_417lid4_geenLoon t false c w k o = false) := by decide

end Wetgeving.BurgerlijkWetboek
