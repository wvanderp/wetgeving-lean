import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Opdracht

/-!
# Burgerlijk Wetboek Boek 7A, titel 9: het beheer van de maatschap (art. 7A:1673–1678)

Bron: BWBR0006000, toestand 1 juli 2025. <https://wetten.overheid.nl/BWBR0006000/2025-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 7A:1673 lid 2: kan de macht tot beheer worden herroepen zolang de maatschap duurt? Staat zij in de maatschapsovereenkomst, dan alleen om een gewichtige reden; is zij later
gegeven, dan "even als eene eenvoudige lastgeving". -/
@[artikel "7A:1673" 2]
def art7A_1673_herroepbaar (bijMaatschapsovereenkomst gewichtigeReden : Bool) : Bool := !bijMaatschapsovereenkomst || gewichtigeReden

/-- **Een later gegeven beheer is te herroepen als een lastgeving, dus net zo vrij als de opdrachtgever een opdracht opzegt** (art. 7:408 lid 1). Het beheer uit de oprichting niet. -/
theorem art7A_1673_alsLastgeving (o : Opzegging) (h : o.doorOpdrachtgever = true) :
    art7A_1673_herroepbaar false false = o.toegestaan ∧ art7A_1673_herroepbaar true false = false := by
  simp [art7A_1673_herroepbaar, Opzegging.toegestaan, h]

/-- Wat de overeenkomst over het beheer zegt. -/
@[artikel "7A:1674", artikel "7A:1675"]
inductive Beheerbeding where
  /-- Art. 7A:1673: deze vennoot is bij bijzonder beding met het beheer belast. -/
  | eenBeheerder
  /-- Art. 7A:1674: meer beheerders, zonder verdeelde werkzaamheden en zonder het beding hieronder. -/
  | meerBeheerders
  /-- Art. 7A:1675: de een mag niets buiten de ander verrichten. -/
  | nietBuitenElkaar
  /-- Art. 7A:1676: geen bijzondere bedingen over het beheer. -/
  | geen
  deriving DecidableEq, Repr

/-- Art. 7A:1673–1676: mag een met het beheer belaste vennoot deze daad van beheer verrichten? `verzet`: een andere vennoot verzette zich voordat de handeling gesloten was.
Een enige beheerder mag het ondanks verzet (1673 lid 1). Leeskeuze bij 1674: ook daar stuit verzet niet, want 1676 geldt alleen zonder bijzondere bedingen. Bij 1675 is
medewerking van de ander nodig, ook als die niet kan meedoen. -/
@[artikel "7A:1673" 1, artikel "7A:1674", artikel "7A:1675", artikel "7A:1676"]
def art7A_beheer_bevoegd (b : Beheerbeding) (verzet medewerkingVanAnder : Bool) : Bool := match b with
  | .eenBeheerder | .meerBeheerders => true
  | .nietBuitenElkaar => medewerkingVanAnder
  | .geen => !verzet

/-- **Zonder beding stuit een tijdig verzet de handeling, met een beheersbeding niet; en wie niet buiten de ander mag, mag niets zonder diens medewerking.** -/
theorem art7A_beheer_verzet : art7A_beheer_bevoegd .geen true false = false ∧ art7A_beheer_bevoegd .geen false false = true ∧ art7A_beheer_bevoegd .eenBeheerder true false = true ∧
    art7A_beheer_bevoegd .meerBeheerders true false = true ∧ art7A_beheer_bevoegd .nietBuitenElkaar false false = false ∧ art7A_beheer_bevoegd .nietBuitenElkaar true true = true := by decide

/-- Art. 7A:1676 onder 2°: mag een vennoot een goed van de maatschap gebruiken? Naar de gewone bestemming, niet tegen haar belang en zonder de anderen hun gebruik te ontnemen. -/
@[artikel "7A:1676"]
def art7A_1676_gebruik (gewoneBestemming tegenBelang hindertAnderen : Bool) : Bool := gewoneBestemming && !tegenBelang && !hindertAnderen

/-- Art. 7A:1676 onder 3°: moeten de anderen meebetalen? In kosten die tot behoud van de goederen nodig zijn. -/
@[artikel "7A:1676"]
def art7A_1676_meebetalen (noodzakelijkTotBehoud : Bool) : Bool := noodzakelijkTotBehoud

/-- Art. 7A:1676 onder 4°: een nieuwigheid aan een onroerende zaak vraagt toestemming van de anderen, "al beweerde hij ook dat dezelve voor de maatschap voordeelig waren". -/
@[artikel "7A:1676"]
def art7A_1676_nieuwigheid (toestemmingAnderen _voordelig : Bool) : Bool := toestemmingAnderen

/-- **Gebruiken mag, verbouwen niet op eigen houtje, hoe voordelig ook; onderhoud betaalt ieder mee.** -/
theorem art7A_1676_goederen : art7A_1676_gebruik true false false = true ∧ art7A_1676_gebruik true true false = false ∧ art7A_1676_gebruik true false true = false ∧
    art7A_1676_gebruik false false false = false ∧ art7A_1676_meebetalen true = true ∧ art7A_1676_meebetalen false = false ∧ art7A_1676_nieuwigheid false true = false ∧ art7A_1676_nieuwigheid true false = true := by decide

/-- Wat een derde wordt in wiens gunst een vennoot over zijn aandeel beschikt. -/
@[artikel "7A:1678"]
inductive Derdenpositie where
  | buitenstaander
  | deelgenootInAandeel
  | medelid
  deriving DecidableEq, Repr

/-- Art. 7A:1678: ieder vennoot mag een derde als deelgenoot in zijn aandeel aannemen; medelid van de maatschap wordt die alleen met toestemming van de anderen, ook als de vennoot beheerder is. -/
@[artikel "7A:1678"]
def art7A_1678_positie (aangenomen toestemmingAnderen _beheerder : Bool) : Derdenpositie :=
  if !aangenomen then .buitenstaander else if toestemmingAnderen then .medelid else .deelgenootInAandeel

/-- **Ook de beheerder kan niet eigenhandig een nieuwe vennoot binnenhalen.** -/
theorem art7A_1678_medelid (b : Bool) : art7A_1678_positie true false b = .deelgenootInAandeel ∧ art7A_1678_positie true true b = .medelid ∧ art7A_1678_positie false true b = .buitenstaander := by cases b <;> decide

end Wetgeving.BurgerlijkWetboek
