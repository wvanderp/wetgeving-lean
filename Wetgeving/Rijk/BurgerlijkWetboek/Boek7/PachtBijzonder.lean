import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.PachtPrijs
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.PachtVoorkeur

/-!
# Burgerlijk Wetboek Boek 7, titel 5: bijzondere pacht en slotbepalingen (art. 7:385–7:394 en 7:398–7:399e)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Hier staan land met een openbare bestemming (7:385–7:387), reservaten (7:388–7:394), overlijden bij teeltpacht en pacht onder 7:397 (7:398), van welke regels niet mag worden afgeweken (7:399), verboden bedingen (7:399a–7:399c), zakelijke
rechten (7:399d) en de zetboer (7:399e). Klein los land, teeltpacht en 7:397 staan in `PachtLosLand.lean`.

**Lezingen.**
1. *Einde bij een reservaat (7:390 en 7:391).* "in zoverre" in afwijking van 7:325: alleen de duur van zes jaar en de verlenging met zes jaar zijn anders; voor een hoeve dus korter dan de gewone twaalf. De
   verlenging geldt ook na een korte duur, waar 7:325 lid 6 en 7 haar niet toelaten. Is 7:325 zelf uitgesloten (7:395 tot en met 7:397), dan valt er niets af te wijken en gelden 7:390 en 7:391 lid 1 niet. Andere lezing: zij gelden ook dan.
2. *Hoogste vergoeding (7:393 lid 2 en 3).* De laagste van twee grenzen telt: de goedgekeurde pachtprijs en de grens uit de maatregel van bestuur.
3. *Voortzetting (7:398 lid 2 en 3).* Wie de mededeling doet, zegt de tekst niet. De maand of de drie maanden eindigen op een werkdag (Algemene termijnenwet).
4. *Afwijken (7:399).* Een beding ten nadele van de pachter is vernietigbaar (3:40 lid 2), zoals bij de andere titels. Afspreken dat 7:396 of 7:397 geldt, is geen afwijking: de wet laat dat zelf toe.
5. *Lasten (7:399a naast 7:329).* 7:399a verklaart nietig elk beding dat publiekrechtelijke lasten bij de pachter legt; 7:329 laat dat voor landinrichting ten dele toe en gaat als bijzondere regel voor.
6. *Zakelijk recht voor onbepaalde tijd (7:399d lid 1).* De dag vijfentwintig jaar na de vestiging telt nog mee. Een recht met een einddatum duurt vijfentwintig jaar als de laatste dag de dag vóór die verjaardag is.
7. *De rest beëindigen (7:387 lid 3).* De tekst noemt geen dag. Wij nemen de dag van het bericht. Dat kan pas vanaf de gedeeltelijke beëindiging. Bij 7:374 en 7:377 noemt de wet de dag wel.
8. *Herziening bij een reservaat (7:392).* Daarvoor is een verzoek van art. 7:326 lid 1 nodig: 7:392 geeft een extra grond, geen eigen procedure.

**Invoer.** De maatregel van bestuur van 7:393 lid 3 (niet gezocht), de aanwijzing van natuurorganisaties bij koninklijk besluit, en de oordelen van de grondkamer.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Land met een openbare bestemming (art. 7:385 tot en met 7:387) -/

/-- Wie eigenaar is van land dat voor openbaar nut is bestemd (art. 7:385, aanhef). -/
@[artikel "7:385"]
inductive Openbareigenaar where
  | rijk | provincie | gemeente
  /-- Een lichaam met rechtspersoonlijkheid volgens de Wet gemeenschappelijke regelingen. -/
  | gemeenschappelijkeRegeling (rechtspersoon : Bool)
  | waterschap | veenschap | veenpolder
  | ander
  deriving DecidableEq, Repr

/-- De bedingen van art. 7:385 onder a tot en met d. -/
@[artikel "7:385"]
inductive Openbaarnutbeding where
  /-- a: de overeenkomst geldt voor de afgesproken tijd. -/
  | afgesprokenDuur
  /-- b: geen verlenging na een tijdige opzegging. -/
  | geenVerlenging
  /-- c: de pachter kan geen machtiging vragen om het gepachte te veranderen. -/
  | geenMachtiging
  /-- d: de verpachter kan te allen tijde beëindigen als de bestemming dat naar zijn oordeel noodzakelijk maakt. -/
  | altijdBeeindigen
  deriving DecidableEq, Repr

/-- De goedkeuring van zo'n beding (art. 7:385 en 7:386). -/
@[artikel "7:385", artikel "7:386"]
structure Openbaarnutverzoek where
  eigenaar : Openbareigenaar
  /-- Het is zijn eigen hoeve of los land. -/
  inEigendom : Bool := true
  /-- Hij heeft er een bestemming aan gegeven voor niet tot de landbouw betrekkelijke doeleinden van openbaar nut. -/
  bestemdVoorOpenbaarNut : Bool := true
  /-- Art. 7:386: de bestemming kan het beding redelijkerwijs noodzakelijk maken. -/
  kanNoodzakelijkZijn : Bool := true
  /-- Wat de grondkamer van de bestemming zelf vindt. Dat telt niet (art. 7:386, tweede zin). -/
  bestemmingVerstandig : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:385 en 7:386: keurt de grondkamer het beding goed? -/
@[artikel "7:385", artikel "7:386"]
def Openbaarnutverzoek.goedgekeurd (o : Openbaarnutverzoek) : Bool :=
  (match o.eigenaar with
    | .rijk | .provincie | .gemeente | .waterschap | .veenschap | .veenpolder => true
    | .gemeenschappelijkeRegeling r => r
    | .ander => false) && o.inEigendom && o.bestemdVoorOpenbaarNut && o.kanNoodzakelijkZijn

/-- Staat er een goedgekeurd beding in de overeenkomst? `none`: het beding is er niet, of er is geen goedkeuring gevraagd. -/
@[artikel "7:385"]
def metBeding (o : Option Openbaarnutverzoek) : Bool := o.any (·.goedgekeurd)

/-- Art. 7:385 onder a: de duur in maanden: met dit beding de afgesproken tijd, anders de wettelijke als die langer is, tenzij de grondkamer een kortere duur goedkeurde (art. 7:325 lid 3). Bij reservaatpacht is de wettelijke duur
zes jaar (art. 7:390); met `hoeveregels` is die van een hoeve van toepassing (art. 7:313 lid 3). -/
@[artikel "7:385"]
def art7_385_a_duur (beding : Option Openbaarnutverzoek) (r : Pachtregime) (p : Pachtgoed) (afgesproken : Nat) (kortGoedgekeurd reservaatpacht hoeveregels : Bool := false) : Nat :=
  if metBeding beding || kortGoedgekeurd then afgesproken else max afgesproken ((art7_390_duur r reservaatpacht p hoeveregels).getD 0)

/-- Art. 7:385 onder b: blijft verlenging uit? "indien en voorzover": pas de regel per deel van het verpachte toe. Als de verpachter bij exploot of aangetekend schrijven uiterlijk zes maanden voor het einde van de termijn opzegt, omdat verlenging met de bestemming onverenigbaar is. `termijnTot`: de laatste dag van de termijn. -/
@[artikel "7:385"]
def art7_385_b_geenVerlenging (beding : Option Openbaarnutverzoek) (op termijnTot : Dag) (vorm : Pachtbericht) (onverenigbaar : Bool) : Bool :=
  metBeding beding && decide (op < maandenEerder (termijnTot + 1) 6) && vorm.formeel && onverenigbaar

/-- Art. 7:385 onder c met 7:348 lid 2: kan de pachter machtiging vragen? -/
@[artikel "7:385", artikel "7:348" 2]
def art7_385_c_magMachtigen (beding : Option Openbaarnutverzoek) (v : Pachtverandering) (r : Pachtregime) : Bool := !metBeding beding && v.magMachtigen r true

/-- Art. 7:385 onder d: kan de verpachter op elk moment beëindigen? Zijn eigen oordeel over de noodzaak is genoeg. -/
@[artikel "7:385"]
def art7_385_d_magBeeindigen (beding : Option Openbaarnutverzoek) (noodzakelijkNaarOordeelVerpachter : Bool) : Bool := metBeding beding && noodzakelijkNaarOordeelVerpachter

/-- Art. 7:387 lid 1 en 2: het aantal dagen waarover de pachter schadeloos wordt gesteld. Bij het beding van onder b niets; bij dat van onder d de tijd die hij nog had kunnen blijven. -/
@[artikel "7:387" 1, artikel "7:387" 2]
def art7_387_dagen (b : Openbaarnutbeding) (beeindigd hadKunnenBlijvenTot : Dag) : Nat := if b == .altijdBeeindigen then hadKunnenBlijvenTot - beeindigd else 0

/-- Art. 7:387 lid 3: de dag waarop de pachter na een gedeeltelijke beëindiging ook de rest beëindigt (lezing 7): met een aangetekende brief binnen een maand. -/
@[artikel "7:387" 3]
def art7_387_lid3_restEindigt (beeindigd bericht : Dag) (vorm : Pachtbericht) : Option Dag :=
  ({ vanaf := beeindigd, eindeDeel := bericht, bericht := some (bericht, vorm) } : Deelbeeindiging).restEindigt

/-- **De grondkamer kijkt alleen of het beding bij de bestemming past, niet of de bestemming verstandig is.** Een particulier kan zulke bedingen niet laten goedkeuren. -/
theorem art7_385_386_goedkeuring :
    (∀ e ∈ [Openbareigenaar.rijk, .provincie, .gemeente, .waterschap, .veenschap, .veenpolder, .gemeenschappelijkeRegeling true], ({ eigenaar := e } : Openbaarnutverzoek).goedgekeurd = true ∧ ({ eigenaar := e, bestemmingVerstandig := false } : Openbaarnutverzoek).goedgekeurd = true) ∧
    ({ eigenaar := .ander } : Openbaarnutverzoek).goedgekeurd = false ∧ ({ eigenaar := .gemeenschappelijkeRegeling false } : Openbaarnutverzoek).goedgekeurd = false ∧ ({ eigenaar := .rijk, inEigendom := false } : Openbaarnutverzoek).goedgekeurd = false ∧
    ({ eigenaar := .rijk, bestemdVoorOpenbaarNut := false } : Openbaarnutverzoek).goedgekeurd = false ∧ ({ eigenaar := .rijk, kanNoodzakelijkZijn := false } : Openbaarnutverzoek).goedgekeurd = false := by decide

/-- **Op een oefenterrein kan de pacht korter duren, op tijd aflopen en zelfs tussendoor eindigen.** Alleen bij dat laatste krijgt de pachter de resterende tijd vergoed, en bij een deel mag hij binnen een maand ook van de rest af. -/
theorem art7_385_387_gevolgen : let land : Pachtgoed := { land := true, landbouw := true }; let tot := Datum.nr ⟨2032, 3, 31⟩
    let ja : Option Openbaarnutverzoek := some { eigenaar := .rijk }; let particulier : Option Openbaarnutverzoek := some { eigenaar := .ander }
    art7_385_a_duur ja .gewoon land 24 = 24 ∧ art7_385_a_duur none .gewoon land 24 = 72 ∧ art7_385_a_duur none .gewoon land 100 = 100 ∧ art7_385_a_duur none .gewoon land 24 true = 24 ∧ art7_385_a_duur none .gewoon { land with gebouwen := true } 72 = 144 ∧ art7_385_a_duur none .gewoon land 72 false false true = 144 ∧ art7_385_a_duur none .gewoon { land with gebouwen := true } 72 false true = 72 ∧ art7_385_a_duur particulier .gewoon land 24 = 72 ∧
    art7_385_b_geenVerlenging ja (Datum.nr ⟨2032, 3, 31⟩) (Datum.nr ⟨2032, 9, 30⟩) .exploot true = true ∧ art7_385_b_geenVerlenging ja (Datum.nr ⟨2030, 8, 31⟩) (Datum.nr ⟨2031, 2, 28⟩) .exploot true = true ∧
    art7_385_b_geenVerlenging ja (Datum.nr ⟨2030, 9, 1⟩) (Datum.nr ⟨2031, 2, 28⟩) .exploot true = false ∧
    art7_385_b_geenVerlenging ja (Datum.nr ⟨2031, 9, 30⟩) tot .exploot true = true ∧ art7_385_b_geenVerlenging ja (Datum.nr ⟨2031, 10, 1⟩) tot .exploot true = false ∧ art7_385_b_geenVerlenging ja (Datum.nr ⟨2031, 9, 1⟩) tot .anders true = false ∧
    art7_385_b_geenVerlenging ja (Datum.nr ⟨2031, 9, 1⟩) tot .exploot false = false ∧ art7_385_b_geenVerlenging none (Datum.nr ⟨2031, 9, 1⟩) tot .exploot true = false ∧
    art7_385_c_magMachtigen ja { noodzakelijkVoorDoelmatigGebruik := true } .gewoon = false ∧ art7_385_c_magMachtigen none { noodzakelijkVoorDoelmatigGebruik := true } .gewoon = true ∧
    art7_385_d_magBeeindigen ja true = true ∧ art7_385_d_magBeeindigen ja false = false ∧ art7_385_d_magBeeindigen none true = false ∧ art7_385_d_magBeeindigen particulier true = false ∧
    art7_387_dagen .geenVerlenging 100 400 = 0 ∧ art7_387_dagen .altijdBeeindigen 100 400 = 300 ∧
    art7_387_lid3_restEindigt (Datum.nr ⟨2030, 1, 7⟩) (Datum.nr ⟨2030, 2, 7⟩) .aangetekendeBrief = some (Datum.nr ⟨2030, 2, 7⟩) ∧ art7_387_lid3_restEindigt (Datum.nr ⟨2030, 1, 7⟩) (Datum.nr ⟨2030, 2, 8⟩) .aangetekendeBrief = none ∧
    art7_387_lid3_restEindigt (Datum.nr ⟨2030, 1, 7⟩) (Datum.nr ⟨2030, 1, 8⟩) .anders = none ∧ art7_387_lid3_restEindigt (Datum.nr ⟨2030, 1, 7⟩) (Datum.nr ⟨2030, 1, 6⟩) .aangetekendeBrief = none := by decide +kernel

/-! ## Reservaten (art. 7:388 tot en met 7:394) -/

/-- Wie de grond in een natuurgebied verwierf (art. 7:388). -/
@[artikel "7:388", artikel "7:389" 2]
inductive Reservaateigenaar where
  | staat
  | andereOverheid
  /-- Een particuliere terreinbeherende natuurbeschermingsorganisatie. `aangewezen`: bij koninklijk besluit. -/
  | natuurorganisatie (aangewezen : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:388: is dit een reservaat? De eigendom of erfpacht van landbouwgrond is verworven door een van de genoemde partijen, en er kan een beheer voor natuur- en landschapsbehoud worden gevoerd zonder dat dit alleen via een beheersovereenkomst met boeren loopt. -/
@[artikel "7:388"]
def art7_388_reservaat (e : Reservaateigenaar) (eigendomOfErfpacht natuurbeheerMogelijk alleenViaBeheersovereenkomst : Bool) : Bool :=
  (match e with
    | .staat | .andereOverheid => true
    | .natuurorganisatie a => a
    | .ander => false) && eigendomOfErfpacht && natuurbeheerMogelijk && !alleenViaBeheersovereenkomst

/-- Een verplichting voor natuur en landschap in een pachtovereenkomst (art. 7:389). -/
@[artikel "7:389" 1, artikel "7:389" 2]
structure Natuurverplichting where
  /-- De hoeve of het los land ligt in een reservaat. -/
  inReservaat : Bool := true
  /-- Zij richt de opzet en de bedrijfsvoering op het behoud van natuur en landschap. -/
  gerichtOpBehoud : Bool := true
  /-- Lid 2 onder a: wie de percelen in eigendom of erfpacht verwierf. -/
  eigenaar : Reservaateigenaar := .staat
  /-- Lid 2 onder b: gewenst voor de instandhouding of ontwikkeling van de aanwezige waarden. -/
  gewenst : Bool := true
  /-- Lid 2 onder c: er is een vergoeding voor bedongen. -/
  vergoeding : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:389 lid 1: kan de verplichting in de overeenkomst worden opgenomen? -/
@[artikel "7:389" 1]
def Natuurverplichting.mag (n : Natuurverplichting) : Bool := n.inReservaat && n.gerichtOpBehoud

/-- Art. 7:389 lid 2: staat vast dat de verplichting niet buitensporig is? Als aan a, b en c is voldaan. Onder a noemt alleen de Staat en een aangewezen natuurorganisatie, dus niet een andere overheid. -/
@[artikel "7:389" 2]
def Natuurverplichting.nietBuitensporig (n : Natuurverplichting) : Bool :=
  n.inReservaat && (n.eigenaar == .staat || n.eigenaar == .natuurorganisatie true) && n.gewenst && n.vergoeding

/-- Art. 7:389 lid 2 met 7:319 lid 1 onder b: moet de grondkamer deze verplichting als buitensporig zien? `oordeel`: wat zij zonder lid 2 zou vinden. -/
@[artikel "7:389" 2, artikel "7:319" 1]
def Natuurverplichting.buitensporig (n : Natuurverplichting) (oordeel : Bool) : Bool := oordeel && !n.nietBuitensporig

/-- Art. 7:391 lid 1: de eerste dag na de volgende termijn als art. 7:389 is toegepast: telkens zes jaar erbij, "in afwijking van artikel 325". Dus ook na een kortere goedgekeurde duur, waar art. 7:325 lid 6 en 7 dat niet toelaten. `none`: art. 7:389
is niet toegepast, of 7:325 geldt niet (lezing 1). -/
@[artikel "7:391" 1]
def art7_391_lid1_verlengd (r : Pachtregime) (reservaatpacht : Bool) (einde : Dag) : Option Dag := if r.geldt { artikel := 325 } && reservaatpacht then some (eersteDagNaMaanden einde 72) else none

/-- Art. 7:392: herziet de grondkamer de andere bepalingen dan de tegenprestatie? Bij reservaatpacht ook als dat gewenst is voor de natuurwaarden. Anders gelden de eisen van art. 7:326 lid 2. `verzoekMag`: het verzoek kan volgens art. 7:326 lid 1 (lezing 8). -/
@[artikel "7:392", artikel "7:326" 1]
def art7_392_herziet (r : Pachtregime) (reservaatpacht verzoekMag bijzonder algemeenVerzet redelijkVerzet gewenstVoorNatuur : Bool) : Bool :=
  art7_326_lid2_herziet r verzoekMag bijzonder algemeenVerzet redelijkVerzet || (reservaatpacht && verzoekMag && gewenstVoorNatuur)

/-- **In een natuurgebied van de Staat kan de verpachter eisen dat de boer laat maait, als hij daar iets voor betaalt.** Is het land van een provincie, dan beoordeelt de grondkamer gewoon of de eis te zwaar is. -/
theorem art7_388_389_natuur : let n : Natuurverplichting := {}
    art7_388_reservaat .staat true true false = true ∧ art7_388_reservaat .andereOverheid true true false = true ∧ art7_388_reservaat (.natuurorganisatie true) true true false = true ∧ art7_388_reservaat (.natuurorganisatie false) true true false = false ∧
    art7_388_reservaat .ander true true false = false ∧ art7_388_reservaat .staat false true false = false ∧ art7_388_reservaat .staat true false false = false ∧ art7_388_reservaat .staat true true true = false ∧
    n.mag = true ∧ { n with inReservaat := false }.mag = false ∧ { n with gerichtOpBehoud := false }.mag = false ∧
    n.buitensporig true = false ∧ { n with eigenaar := .natuurorganisatie true }.buitensporig true = false ∧ { n with eigenaar := .andereOverheid }.buitensporig true = true ∧ { n with gewenst := false }.buitensporig true = true ∧
    { n with vergoeding := false }.buitensporig true = true ∧ { n with inReservaat := false }.buitensporig true = true ∧ { n with vergoeding := false }.buitensporig false = false ∧
    (let v : Goedkeuringsvraag := { regime := .gewoon, hoogsteToegelaten := none, buitensporigeVerplichtingen := n.buitensporig true }
     art7_319_lid1_keurtGoed v false = true ∧ art7_319_lid1_keurtGoed { v with buitensporigeVerplichtingen := { n with vergoeding := false }.buitensporig true } false = false) := by decide

/-- **In een reservaat duurt ook de pacht van een hoeve zes jaar in plaats van twaalf, en komt er telkens zes jaar bij.** De verpachter kan daar bovendien opzeggen voor natuurbeheer (7:391 lid 2). -/
theorem art7_390_392_duur (u g : Dag) : let hoeve : Pachtgoed := { land := true, landbouw := true, gebouwen := true }
    art7_390_duur .gewoon true hoeve = some 72 ∧ art7_390_duur .gewoon false hoeve = some 144 ∧ art7_390_duur .gewoon true { land := true, landbouw := true } = some 72 ∧ art7_390_duur { hoogstensZes := true } true hoeve = none ∧ art7_391_lid1_verlengd .gewoon true (Datum.nr ⟨2032, 4, 1⟩) = some (Datum.nr ⟨2038, 4, 1⟩) ∧ art7_391_lid1_verlengd .gewoon false u = none ∧ art7_391_lid1_verlengd { hoogstensZes := true } true u = none ∧
    (Pachtgrond.natuurbeheer true true).voldoet u g = true ∧ (Pachtgrond.natuurbeheer false true).voldoet u g = false ∧
    art7_392_herziet .gewoon true true false true true true = true ∧ art7_392_herziet .gewoon false true false false false true = false ∧ art7_392_herziet .gewoon true true false false false false = false ∧ art7_392_herziet .gewoon false true true false false false = true ∧
    art7_392_herziet .gewoon true false true false false true = false :=
  ⟨by decide, by decide, by decide, by decide, by decide +kernel, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- Art. 7:393 lid 2 en 3: de hoogste vergoeding: niet meer dan de pachtprijs uit een door de grondkamer goedgekeurde overeenkomst, en niet meer dan de maatregel van bestuur toelaat (lezing 2). Is er geen goedgekeurde prijs, dan geldt alleen de maatregel. -/
@[artikel "7:393" 2, artikel "7:393" 3]
def art7_393_hoogste (goedgekeurdePrijs : Option Nat) (maatregel : Option Nat) : Option Nat := match goedgekeurdePrijs, maatregel with
  | some p, some m => some (min p m)
  | some p, none => some p
  | none, m => m

/-- Art. 7:393 lid 1 en 2: past dit bij de grens? De vergoeding is geen pachtprijs en telt daar dus niet bij op; elk van beide heeft een eigen grens. -/
@[artikel "7:393" 1, artikel "7:393" 2]
def art7_393_binnenGrenzen (pachtprijs vergoeding : Nat) (grensPrijs grensVergoeding : Option Nat) : Bool := grensPrijs.all (decide <| pachtprijs ≤ ·) && grensVergoeding.all (decide <| vergoeding ≤ ·)

/-- Waarop een verzoek om de vergoeding te herzien steunt (art. 7:394 lid 1). -/
@[artikel "7:394" 1]
inductive Vergoedingsverzoek where
  /-- a: vóór het verstrijken van een pachtperiode van drie jaar, die op `begin` begon. -/
  | driejaarsperiode (begin : Dag)
  /-- b: binnen een jaar na de inwerkingtreding van een wijziging van de maatregel van bestuur. `volgendPachtjaar`: de aanvang van het pachtjaar na die dag. -/
  | nieuweRegels (inwerking volgendPachtjaar : Dag)
  deriving DecidableEq, Repr

/-- Art. 7:394 lid 1: is het verzoek op tijd? -/
@[artikel "7:394" 1]
def Vergoedingsverzoek.opTijd (op : Dag) : Vergoedingsverzoek → Bool
  | .driejaarsperiode begin => decide (begin ≤ op) && decide (op < eersteDagNaMaanden begin 36)
  | .nieuweRegels inwerking _ => decide (inwerking ≤ op) && decide (op ≤ termijnEinde inwerking 1)

/-- Art. 7:394 lid 2 tot en met 4: vanaf wanneer de vergoeding is herzien; `none`: de grondkamer herziet niet. Zij herziet als redelijkheid en billijkheid dat verlangen of gewijzigde omstandigheden het rechtvaardigen. -/
@[artikel "7:394" 2, artikel "7:394" 3, artikel "7:394" 4]
def Vergoedingsverzoek.herzienVanaf (v : Vergoedingsverzoek) (op : Dag) (redelijkEnBillijk gewijzigdeOmstandigheden : Bool) : Option Dag :=
  if v.opTijd op && (redelijkEnBillijk || gewijzigdeOmstandigheden) then some (match v with
    | .driejaarsperiode begin => eersteDagNaMaanden begin 36
    | .nieuweRegels _ volgend => volgend) else none

/-- Art. 7:394 lid 5: beslist de Centrale Grondkamer met de nieuwe regelen? Als die na de beslissing van de grondkamer zijn herzien en een partij erom vraagt. -/
@[artikel "7:394" 5]
def art7_394_lid5_nieuweRegelen (beslisdagGrondkamer herzienOp : Dag) (verzoekVanPartij : Bool) : Bool := decide (beslisdagGrondkamer < herzienOp) && verzoekVanPartij

/-- **De vergoeding voor natuurbeheer komt naast de pachtprijs, maar mag niet hoger zijn dan die prijs.** Zij kan elke drie jaar worden herzien, en als de regels veranderen binnen een jaar. -/
theorem art7_393_394_vergoeding : let b := Datum.nr ⟨2026, 11, 1⟩; let nw := Vergoedingsverzoek.nieuweRegels (Datum.nr ⟨2027, 7, 1⟩) (Datum.nr ⟨2027, 11, 1⟩)
    art7_393_hoogste (some 800) (some 600) = some 600 ∧ art7_393_hoogste (some 500) (some 600) = some 500 ∧ art7_393_hoogste (some 500) none = some 500 ∧ art7_393_hoogste none (some 600) = some 600 ∧
    art7_393_binnenGrenzen 800 600 (some 800) (some 600) = true ∧ art7_393_binnenGrenzen 800 601 (some 800) (some 600) = false ∧ art7_393_binnenGrenzen 801 1 (some 800) (some 600) = false ∧ art7_393_binnenGrenzen 900 900 none none = true ∧
    (Vergoedingsverzoek.driejaarsperiode b).herzienVanaf (Datum.nr ⟨2029, 10, 31⟩) true false = some (Datum.nr ⟨2029, 11, 1⟩) ∧ (Vergoedingsverzoek.driejaarsperiode b).herzienVanaf (Datum.nr ⟨2029, 11, 1⟩) true false = none ∧
    (Vergoedingsverzoek.driejaarsperiode b).herzienVanaf (b - 1) true false = none ∧ (Vergoedingsverzoek.driejaarsperiode b).herzienVanaf b false false = none ∧ (Vergoedingsverzoek.driejaarsperiode b).herzienVanaf b false true = some (Datum.nr ⟨2029, 11, 1⟩) ∧
    nw.herzienVanaf (Datum.nr ⟨2028, 7, 1⟩) true false = some (Datum.nr ⟨2027, 11, 1⟩) ∧ nw.herzienVanaf (Datum.nr ⟨2028, 7, 2⟩) true false = none ∧ nw.herzienVanaf (Datum.nr ⟨2027, 6, 30⟩) true false = none ∧ nw.herzienVanaf (Datum.nr ⟨2027, 7, 1⟩) true false = some (Datum.nr ⟨2027, 11, 1⟩) ∧
    art7_394_lid5_nieuweRegelen 100 101 true = true ∧ art7_394_lid5_nieuweRegelen 100 100 true = false ∧ art7_394_lid5_nieuweRegelen 100 101 false = false := by decide +kernel

/-! ## Overlijden bij teeltpacht en onder 7:397 (art. 7:398) -/

/-- Wie een pacht onder 7:396 of 7:397 na de dood van de pachter kan voortzetten. -/
@[artikel "7:398" 2]
inductive Voortzetter where
  /-- `p`: wat hij van de pachter was. -/
  | relatie (p : Pachtrelatie)
  | onderpachter
  deriving DecidableEq, Repr

/-- Art. 7:398 lid 2: partner, bloed- of aanverwant in de rechte lijn, pleegkind, medepachter of onderpachter. -/
@[artikel "7:398" 2]
def Voortzetter.mag : Voortzetter → Bool
  | .relatie p => p.naaste || p == .medepachter
  | .onderpachter => true

/-- Art. 7:398 lid 2 en 3: zet deze persoon de pacht voort? Vanzelf, tenzij de verpachter schriftelijk wordt meegedeeld dat daarvan wordt afgezien: binnen een maand na het overlijden bij 7:396, binnen drie maanden bij 7:397 (lezing 3). `none`: het artikel geldt niet.
Valt de pacht onder allebei, dan volstaat de langste termijn. -/
@[artikel "7:398" 2, artikel "7:398" 3]
def art7_398_zetVoort (r : Pachtregime) (v : Voortzetter) (overleden : Dag) (afgezien : Option (Dag × Verklaringsvorm)) : Option Bool :=
  let zeven := r.hoogstensZes || r.langerDanZes
  if r.teelt || zeven then some (v.mag && !afgezien.any fun (d, w) => w.voldoet true && binnenPachtmaanden overleden (if zeven then 3 else 1) d) else none

/-- **Sterft een pachter van bietenland, dan gaat zijn dochter vanzelf verder, tenzij zij binnen een maand schriftelijk afziet.** Onder 7:397 heeft zij drie maanden. Bij gewone pacht geldt 7:366. -/
theorem art7_398_voortzetten : let o := Datum.nr ⟨2026, 3, 2⟩; let dochter := Voortzetter.relatie pachtkind; let t : Pachtregime := { teelt := true }; let l : Pachtregime := { hoogstensZes := true }
    let af (d : Datum) : Option (Dag × Verklaringsvorm) := some (d.nr, .schriftelijk)
    art7_398_zetVoort t dochter o none = some true ∧ art7_398_zetVoort t dochter o (af ⟨2026, 4, 2⟩) = some false ∧ art7_398_zetVoort t dochter o (af ⟨2026, 4, 3⟩) = some true ∧ art7_398_zetVoort t dochter o (some (Datum.nr ⟨2026, 3, 9⟩, .mondeling)) = some true ∧
    art7_398_zetVoort l dochter o (af ⟨2026, 6, 2⟩) = some false ∧ art7_398_zetVoort l dochter o (af ⟨2026, 6, 3⟩) = some true ∧ art7_398_zetVoort { langerDanZes := true } dochter o (af ⟨2026, 6, 2⟩) = some false ∧
    art7_398_zetVoort t (.relatie (.bloedverwant ⟨1, 1⟩)) o none = some false ∧ art7_398_zetVoort t (.relatie .medepachter) o none = some true ∧ art7_398_zetVoort t .onderpachter o none = some true ∧
    art7_398_zetVoort .gewoon dochter o none = none ∧ art7_398_zetVoort { klein := true } dochter o none = none ∧ eindigtDoorDood t = some false ∧ eindigtDoorDood l = some false := by decide +kernel

/-! ## Afwijken en verboden bedingen (art. 7:399 tot en met 7:399c) -/

/-- Art. 7:399: noemt het artikel deze bepaling? "311 tot en met 314, 317 tot en met 332, 335, 345, 347, 348, 350, 352 lid 3, 353, 354 leden 2–5, 360 tot en met 383, 384 leden 2 en 3, 389 lid 2, 390 tot en met 394, 395 lid 4 en artikel 396, leden 2 tot en met 4, en artikel 398". -/
@[artikel "7:399"]
def art7_399_genoemd (b : Pachtbepaling) : Bool :=
  b.tussen 311 314 || b.tussen 317 332 || b.tussen 335 335 || b.tussen 345 345 || b.tussen 347 348 || b.tussen 350 350 || (b.tussen 352 352 && b.lid == some 3) || b.tussen 353 353 ||
  (b.tussen 354 354 && b.lid.any fun l => decide (2 ≤ l) && decide (l ≤ 5)) || b.tussen 360 383 || (b.tussen 384 384 && (b.lid == some 2 || b.lid == some 3)) || (b.tussen 389 389 && b.lid == some 2) || b.tussen 390 394 ||
  (b.tussen 395 395 && b.lid == some 4) || (b.tussen 396 396 && b.lid.any fun l => decide (2 ≤ l) && decide (l ≤ 4)) || b.tussen 398 398

/-- Art. 7:399: het gevolg van een beding dat ten nadele van de pachter van deze bepaling afwijkt (lezing 4). Een bepaling die voor deze pacht niet geldt, kan ook niet worden geschonden. -/
@[artikel "7:399", artikel "3:40" 2]
def art7_399_beding (r : Pachtregime) (b : Pachtbepaling) (tenNadelePachter : Bool) : Geldigheid := halfdwingend tenNadelePachter (!(art7_399_genoemd b && r.geldt b))

/-- **De opsomming van 7:399, voluit.** Van de meeste regels over het onderhoud door de verpachter (7:336–7:344) en van 7:333 mag dus wel worden afgeweken. -/
theorem art7_399_opsomming (b : Pachtbepaling) (r : Pachtregime) :
    (List.range' 311 89).filter (fun n => art7_399_genoemd { artikel := n }) = List.range' 311 4 ++ List.range' 317 16 ++ [335, 345, 347, 348, 350, 353] ++ List.range' 360 24 ++ List.range' 390 5 ++ [398] ∧
    [352, 354, 384, 389, 395, 396].map (fun a => (List.range' 1 7).filter fun l => art7_399_genoemd { artikel := a, lid := some l }) = [[3], [2, 3, 4, 5], [2, 3], [2], [4], [2, 3, 4]] ∧
    [355, 385, 397].map (fun a => (List.range' 1 7).filter fun l => art7_399_genoemd { artikel := a, lid := some l }) = [[], [], []] ∧
    art7_399_beding .gewoon { artikel := 367 } true = .vernietigbaar ∧ art7_399_beding .gewoon { artikel := 333 } true = .geldig ∧ art7_399_beding { hoogstensZes := true } { artikel := 367 } true = .geldig ∧ art7_399_beding r b false = .geldig ∧
    art7_399_genoemd { artikel := 399, letter := some 'a' } = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp [art7_399_beding, halfdwingend], by decide⟩

/-- Art. 7:399a: het gevolg van een beding dat geldelijke lasten van een publiekrechtelijk lichaam geheel of deels bij de pachter legt: nietig, behalve wat art. 7:329 toelaat (lezing 5). -/
@[artikel "7:399a", artikel "7:329"]
def art7_399a_lastenbeding (r : Pachtregime) (publiekeLast : Bool) (regeling : Option Lastenregime329) (tenDele : Bool) : Geldigheid :=
  if r.geldt { artikel := 399, letter := some 'a' } && publiekeLast && !art7_329_bedingGedekt r regeling tenDele then ({} : Wetsstrijd).gevolg .meerzijdig else .geldig

/-- **De waterschapsbelasting kan de verpachter niet doorschuiven, een deel van de kosten van landinrichting wel, behalve bij een perceel tot een hectare.** Onder 7:397 lid 1 is dat vrij, zolang geen maatregel van bestuur anders zegt. -/
theorem art7_399a_waterschap : let g := Pachtregime.gewoon
    art7_399a_lastenbeding g true none true = .nietig ∧ art7_399a_lastenbeding g true none false = .nietig ∧ art7_399a_lastenbeding g false none true = .geldig ∧ art7_399a_lastenbeding g true (some .landinrichting) true = .geldig ∧ art7_399a_lastenbeding { klein := true } true (some .landinrichting) true = .nietig ∧
    art7_399a_lastenbeding g true (some .landinrichting) false = .nietig ∧ art7_399a_lastenbeding { hoogstensZes := true } true none false = .geldig ∧ art7_399a_lastenbeding { hoogstensZes := true, maatregel := true } true none false = .nietig ∧
    art7_399a_lastenbeding { langerDanZes := true } true none false = .nietig ∧ art7_399a_lastenbeding { teelt := true } true none false = .nietig := by decide

/-- Art. 7:399b: geldt een voorwaarde in de pachtovereenkomst? Dat de grondkamer haar geheel of deels ongewijzigd goedkeurt, wordt voor niet geschreven gehouden. De rest van de overeenkomst blijft. -/
@[artikel "7:399b"]
def art7_399b_voorwaardeGeldt (ongewijzigdeGoedkeuring : Bool) : Bool := !ongewijzigdeGoedkeuring

/-- Een beding over geld rond de pacht (art. 7:399c). Bedragen in euro. -/
@[artikel "7:399c" 1, artikel "7:399c" 2, artikel "7:399c" 3]
inductive Pachtgeldbeding where
  /-- Lid 1: de verpachter bedingt een tegenprestatie nadat de grondkamer of de Centrale Grondkamer de overeenkomst of de wijziging heeft vastgesteld (`vastgesteld`). `prijs`: in de overeenkomst; `elders`: prestaties volgens andere overeenkomsten die met de pacht
  verband houden; `geoorloofd`: wat hoogstens mag, `none` zonder grens. -/
  | tegenprestatie (vastgesteld : Bool) (prijs elders : Nat) (geoorloofd : Option Nat)
  /-- Lid 2: tussen de afgaande en de opkomende pachter, over de overgang van het bedrijf. -/
  | overname (bedongen redelijk : Nat)
  /-- Lid 3: voor bemiddeling of andere diensten bij het sluiten, wijzigen of beëindigen. -/
  | bemiddeling (bedongen redelijk : Nat)
  deriving DecidableEq, Repr

/-- Art. 7:399c: is het beding nietig? -/
@[artikel "7:399c" 1, artikel "7:399c" 2, artikel "7:399c" 3]
def Pachtgeldbeding.geldigheid (r : Pachtregime) (p : Pachtgeldbeding) : Geldigheid :=
  let teVeel : Bool := match p with
    | .tegenprestatie vastgesteld prijs elders geoorloofd => r.geldt { artikel := 399, letter := some 'c', lid := some 1 } && vastgesteld && geoorloofd.any (decide <| · < prijs + elders)
    | .overname bedongen redelijk | .bemiddeling bedongen redelijk => decide (redelijk < bedongen)
  if teVeel then ({} : Wetsstrijd).gevolg .meerzijdig else .geldig

/-- **Een te hoge pacht kan niet worden verstopt in een ander contract, en sleutelgeld is nietig.** Dat laatste geldt ook onder 7:397. Een voorwaarde dat de grondkamer niets verandert, telt niet. -/
theorem art7_399b_399c : let g := Pachtregime.gewoon; let vrij : Pachtregime := { hoogstensZes := true }
    (Pachtgeldbeding.tegenprestatie true 800 0 (some 800)).geldigheid g = .geldig ∧ (Pachtgeldbeding.tegenprestatie true 800 1 (some 800)).geldigheid g = .nietig ∧ (Pachtgeldbeding.tegenprestatie true 801 0 (some 800)).geldigheid g = .nietig ∧
    (Pachtgeldbeding.tegenprestatie false 801 0 (some 800)).geldigheid g = .geldig ∧ (Pachtgeldbeding.tegenprestatie true 801 0 none).geldigheid g = .geldig ∧ (Pachtgeldbeding.tegenprestatie true 801 0 (some 800)).geldigheid vrij = .geldig ∧
    (Pachtgeldbeding.overname 101 100).geldigheid vrij = .nietig ∧ (Pachtgeldbeding.overname 100 100).geldigheid g = .geldig ∧ (Pachtgeldbeding.bemiddeling 101 100).geldigheid vrij = .nietig ∧ (Pachtgeldbeding.bemiddeling 100 100).geldigheid g = .geldig ∧
    art7_399b_voorwaardeGeldt true = false ∧ art7_399b_voorwaardeGeldt false = true := by decide

/-! ## Zakelijke rechten en de zetboer (art. 7:399d en 7:399e) -/

/-- Een zakelijk genotsrecht op een hoeve of los land (art. 7:399d lid 1). -/
@[artikel "7:399d" 1]
structure Landbouwgenotsrecht where
  recht : Recht
  goed : Pachtgoed := { land := true, landbouw := true }
  /-- Er staat een vergoeding tegenover, ineens of in termijnen. -/
  vergoeding : Bool := true
  gevestigd : Dag
  /-- De laatste dag van het recht; `none`: voor onbepaalde tijd. -/
  tot : Option Dag
  deriving DecidableEq, Repr

/-- Art. 7:399d lid 1: gelden de pachtregels op dag `d` overeenkomstig? Bij een recht voor vijfentwintig jaar of korter, en bij een recht voor onbepaalde tijd tot vijfentwintig jaar na de vestiging (lezing 6). -/
@[artikel "7:399d" 1]
def Landbouwgenotsrecht.pachtregels (l : Landbouwgenotsrecht) (d : Dag) : Bool :=
  (l.recht == .erfpacht || l.recht == .opstal || l.recht == .vruchtgebruik || l.recht == .gebruikOfBewoning) && (art7_313_lid1_hoeve l.goed || l.goed.losLand || art7_313_lid2_gebouwGeldtAlsLosLand l.goed) && l.vergoeding && decide (l.gevestigd ≤ d) && match l.tot with
    | some t => decide (t < eersteDagNaMaanden l.gevestigd 300) && decide (d ≤ t)
    | none => decide (d ≤ termijnEinde l.gevestigd 25)

/-- Art. 7:399d lid 2: geldt een bepaling over het zakelijke recht zelf? Als de pachtregels gelden, alleen voor zover zij niet in strijd is met een dwingende pachtbepaling. -/
@[artikel "7:399d" 2]
def Landbouwgenotsrecht.eigenRegelGeldt (l : Landbouwgenotsrecht) (d : Dag) (strijdMetDwingendePacht : Bool) : Bool := !(l.pachtregels d && strijdMetDwingendePacht)

/-- **Wie boerenland twintig jaar in erfpacht geeft, ontkomt niet aan de pachtregels.** Bij dertig jaar wel, en bij een recht voor onbepaalde tijd na vijfentwintig jaar. -/
theorem art7_399d_erfpacht : let s := Datum.nr ⟨2026, 1, 1⟩
    let e : Landbouwgenotsrecht := { recht := .erfpacht, gevestigd := s, tot := some (Datum.nr ⟨2050, 12, 31⟩) }
    e.pachtregels (Datum.nr ⟨2050, 1, 1⟩) = true ∧ { e with tot := some (Datum.nr ⟨2051, 1, 1⟩) }.pachtregels (Datum.nr ⟨2030, 1, 1⟩) = false ∧ { e with tot := none }.pachtregels (Datum.nr ⟨2051, 1, 1⟩) = true ∧
    { e with tot := none }.pachtregels (Datum.nr ⟨2051, 1, 2⟩) = false ∧ { e with vergoeding := false }.pachtregels s = false ∧ { e with recht := .hypotheek }.pachtregels s = false ∧ { e with recht := .opstal }.pachtregels s = true ∧ { e with recht := .vruchtgebruik }.pachtregels s = true ∧
    { e with goed := {} }.pachtregels s = false ∧ e.pachtregels (Datum.nr ⟨2051, 1, 1⟩) = false ∧ e.pachtregels (Datum.nr ⟨2050, 12, 31⟩) = true ∧ e.pachtregels (s - 1) = false ∧ { e with recht := .gebruikOfBewoning }.pachtregels s = true ∧ e.eigenRegelGeldt s true = false ∧ e.eigenRegelGeldt s false = true ∧ { e with vergoeding := false }.eigenRegelGeldt s true = true := by decide +kernel

/-- Iemand die voor een ander een boerderij leidt (art. 7:399e lid 2). -/
@[artikel "7:399e" 2]
structure Zetboer where
  /-- De eigenaar of rechthebbende heeft hem de exploitatie van een hoeve of los land overgedragen. -/
  exploitatieOvergedragen : Bool := true
  /-- Hij kreeg daarbij een belangrijke invloed op de leiding van het bedrijf. -/
  belangrijkeInvloed : Bool := true
  /-- Hij krijgt als tegenprestatie een vergoeding. -/
  vergoeding : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:399e lid 2: is dit een zetboer? -/
@[artikel "7:399e" 2]
def Zetboer.isZetboer (z : Zetboer) : Bool := z.exploitatieOvergedragen && z.belangrijkeInvloed && z.vergoeding

/-- Art. 7:399e lid 1: mag hij worden aangesteld of aangesteld blijven? Een zetboer alleen met goedkeuring vooraf van de grondkamer. -/
@[artikel "7:399e" 1]
def Zetboer.magAangesteld (z : Zetboer) (goedkeuringVooraf : Bool) : Bool := !z.isZetboer || goedkeuringVooraf

/-- Art. 7:399e lid 3: mag de grondkamer de aanstelling goedkeuren? Slechts om bijzondere redenen. `voorwaardenRedelijk`: wat zij van de voorwaarden vindt; dat beoordeelt zij niet. -/
@[artikel "7:399e" 3]
def art7_399e_lid3_magGoedkeuren (bijzondereRedenen _voorwaardenRedelijk : Bool) : Bool := bijzondereRedenen

/-- **Een zetboer vraagt een bijzondere reden en goedkeuring vooraf.** Of hij goed wordt betaald, gaat de grondkamer niet aan. Een bedrijfsleider zonder echte invloed is geen zetboer. -/
theorem art7_399e_zetboer (v : Bool) : let z : Zetboer := {}
    z.magAangesteld true = true ∧ z.magAangesteld false = false ∧ art7_399e_lid3_magGoedkeuren true v = true ∧ art7_399e_lid3_magGoedkeuren false v = false ∧ { z with belangrijkeInvloed := false }.magAangesteld false = true ∧ { z with vergoeding := false }.isZetboer = false ∧
    { z with exploitatieOvergedragen := false }.isZetboer = false := by cases v <;> decide

end Wetgeving.BurgerlijkWetboek
