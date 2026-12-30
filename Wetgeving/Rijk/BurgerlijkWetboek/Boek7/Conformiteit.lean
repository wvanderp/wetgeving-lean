import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Consumentenkoop
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.KoopAflevering

/-!
# Burgerlijk Wetboek Boek 7: beantwoordt het geleverde aan de overeenkomst? (art. 7:17–7:19 en 7:50ad–7:50af)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Art. 7:17 geldt voor elke koop, art. 7:18 en 7:18a voor consumentenkoop en art. 7:50ae en 7:50af voor digitale inhoud en digitale diensten. De laatste twee zijn bijna gelijk; daarom rekenen zij hier met dezelfde `Conformiteitsgebrek`.
Wat de koper mocht verwachten, is een oordeel en dus invoer.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Elke koop (art. 7:17) -/

/-- Een monster of model dat aan de koper is getoond of verstrekt (art. 7:17 lid 4). -/
@[artikel "7:17" 4]
structure Monster where
  komtOvereen : Bool
  /-- Het was slechts een aanduiding. -/
  alleenAanduiding : Bool := false
  deriving DecidableEq, Repr

/-- De geleverde zaak naast de overeenkomst (art. 7:17). -/
@[artikel "7:17" 2, artikel "7:17" 3, artikel "7:17" 4, artikel "7:17" 5, artikel "7:17" 6]
structure Geleverd where
  /-- Lid 2: de eigenschappen die de koper mocht verwachten, gelet op de aard van de zaak en wat de verkoper zei. -/
  verwachteEigenschappen : Bool := true
  /-- Lid 2: geschikt voor normaal gebruik. -/
  normaalGebruik : Bool := true
  /-- Lid 2: de koper moest betwijfelen of zij daarvoor geschikt was, zoals bij een sloopauto. -/
  moestTwijfelen : Bool := false
  /-- Lid 2: bij de overeenkomst is een bijzonder gebruik voorzien; `some`: of de zaak daarvoor geschikt is. -/
  bijzonderGebruik : Option Bool := none
  /-- Lid 3: een andere zaak, of van een andere soort. -/
  andereZaak : Bool := false
  /-- Lid 3: getal, maat en gewicht kloppen. -/
  hoeveelheidKlopt : Bool := true
  monster : Option Monster := none
  /-- Lid 6: de oppervlakte van een onroerende zaak wijkt af van de vermelding; `some`: of is aangetoond dat zij meer dan een aanduiding was. -/
  oppervlakteWijktAf : Option Bool := none
  /-- Lid 5: de koper kende de afwijking bij het sluiten, of kon haar redelijkerwijs kennen. -/
  koperBekend : Bool := false
  /-- Lid 5: de afwijking komt door grondstoffen van de koper; `some`: of de verkoper hem had moeten waarschuwen. -/
  grondstoffenKoper : Option Bool := none
  deriving DecidableEq, Repr

namespace Geleverd

/-- Art. 7:17 lid 1–4 en 6: beantwoordt de zaak aan de overeenkomst? -/
@[artikel "7:17" 1, artikel "7:17" 2, artikel "7:17" 3, artikel "7:17" 4, artikel "7:17" 6]
def beantwoordt (g : Geleverd) : Bool :=
  g.verwachteEigenschappen && (g.normaalGebruik || g.moestTwijfelen) && g.bijzonderGebruik.all id && !g.andereZaak && g.hoeveelheidKlopt && g.monster.all (fun m => m.komtOvereen || m.alleenAanduiding) && !g.oppervlakteWijktAf.any id

/-- Art. 7:17 lid 5: kan de koper zich erop beroepen dat de zaak niet aan de overeenkomst beantwoordt? -/
@[artikel "7:17" 5]
def beroep (g : Geleverd) : Bool := !g.beantwoordt && !g.koperBekend && g.grondstoffenKoper.all id

end Geleverd

/-- **Een auto die niet rijdt, deugt niet, tenzij hij als sloopauto is verkocht.** Elf stoelen in plaats van twaalf, een kleinere maat of een andere kleur dan het monster telt ook. Wat de koper zag of kon zien, kan hij niet meer aanvoeren. -/
theorem art7_17_auto : ({} : Geleverd).beroep = false ∧ ({ normaalGebruik := false } : Geleverd).beroep = true ∧ ({ normaalGebruik := false, moestTwijfelen := true } : Geleverd).beroep = false ∧ ({ verwachteEigenschappen := false } : Geleverd).beroep = true ∧
    ({ hoeveelheidKlopt := false } : Geleverd).beroep = true ∧ ({ andereZaak := true } : Geleverd).beroep = true ∧ ({ monster := some ⟨false, false⟩ } : Geleverd).beroep = true ∧ ({ monster := some ⟨false, true⟩ } : Geleverd).beroep = false ∧
    ({ bijzonderGebruik := some false } : Geleverd).beroep = true ∧ ({ normaalGebruik := false, koperBekend := true } : Geleverd).beroep = false := by decide

/-- **Een huis dat vijf vierkante meter kleiner is dan in de advertentie, beantwoordt meestal toch aan de overeenkomst.** De koper moet aantonen dat de maat echt was toegezegd. -/
theorem art7_17_lid6_oppervlakte : ({ oppervlakteWijktAf := some false } : Geleverd).beroep = false ∧ ({ oppervlakteWijktAf := some true } : Geleverd).beroep = true := by decide

/-- **Wie zelf slechte stof bij de kleermaker brengt, kan niet klagen over het pak, tenzij die had moeten waarschuwen.** -/
theorem art7_17_lid5_stof : ({ verwachteEigenschappen := false, grondstoffenKoper := some false } : Geleverd).beroep = false ∧ ({ verwachteEigenschappen := false, grondstoffenKoper := some true } : Geleverd).beroep = true := by decide

/-! ## Consumentenkoop en digitale inhoud (art. 7:18, 7:18a, 7:50ae en 7:50af) -/

/-- Wat een verkoper of handelaar kan aantonen over een publieke mededeling, zoals reclame (art. 7:18 lid 3 en 7:50ae lid 3). -/
@[artikel "7:18" 3, artikel "7:50ae" 3]
structure PubliekeMededeling where
  /-- a: hij kende haar niet en kon haar redelijkerwijs niet kennen. -/
  onbekend : Bool := false
  /-- b: bij het sluiten was zij op vergelijkbare wijze gerectificeerd. -/
  gerectificeerd : Bool := false
  /-- c: zij kon de beslissing niet hebben beïnvloed. -/
  zonderInvloed : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:18 lid 3 en 7:50ae lid 3: is hij aan de mededeling gebonden? De tekst zegt niet of a, b en c alle nodig zijn; één is hier genoeg. -/
@[artikel "7:18" 3, artikel "7:50ae" 3]
def PubliekeMededeling.bindt (m : PubliekeMededeling) : Bool := !(m.onbekend || m.gerectificeerd || m.zonderInvloed)

/-- Een update die niet is geïnstalleerd (art. 7:18 lid 5 en 7:50ae lid 5). -/
@[artikel "7:18" 5, artikel "7:50ae" 5]
structure NietGeinstalleerd where
  /-- De koper liet een redelijke termijn voorbijgaan. -/
  redelijkeTermijnVoorbij : Bool := true
  /-- De afwijking is uitsluitend het gevolg van het ontbreken van de update. -/
  uitsluitendDaardoor : Bool := true
  /-- a: de koper wist van de update en van de gevolgen van niet installeren. -/
  geinformeerd : Bool := true
  /-- b: het kwam door tekortkomingen in de installatie-instructies. -/
  slechteInstructies : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:18 lid 5 en 7:50ae lid 5: gaat de verkoper of handelaar hierdoor vrijuit? -/
@[artikel "7:18" 5, artikel "7:50ae" 5]
def NietGeinstalleerd.bevrijdt (n : NietGeinstalleerd) : Bool := n.redelijkeTermijnVoorbij && n.uitsluitendDaardoor && n.geinformeerd && !n.slechteInstructies

/-- Waarin het geleverde tekortschiet (art. 7:18, 7:18a lid 1, 7:50ad lid 2, 7:50ae en 7:50af lid 1). -/
@[artikel "7:18" 1, artikel "7:18" 2, artikel "7:18" 4, artikel "7:18a" 1, artikel "7:50ad" 2, artikel "7:50ae" 1, artikel "7:50ae" 2, artikel "7:50ae" 4, artikel "7:50af" 1]
inductive Gebreksoort where
  /-- Lid 1 a: beschrijving, hoeveelheid, kwaliteit of een ander kenmerk volgens de overeenkomst. -/
  | overeengekomenKenmerk
  /-- Lid 1 b: bijzonder gebruik dat de koper wenste. `meegedeeldEnAanvaard`: uiterlijk bij het sluiten gezegd en door de verkoper aanvaard. -/
  | gewenstGebruik (meegedeeldEnAanvaard : Bool)
  /-- Lid 1 c: toebehoren en instructies (en bij digitaal klantenservice) volgens de overeenkomst. -/
  | overeengekomenToebehoren
  /-- Lid 1 d: updates volgens de overeenkomst. -/
  | overeengekomenUpdates
  /-- Art. 7:50ad lid 2: niet de meest recente versie bij het sluiten. `andersAfgesproken`; alleen bij digitale inhoud en diensten. -/
  | oudereVersie (andersAfgesproken : Bool)
  /-- Lid 2 a: ongeschikt voor wat gewoonlijk met dit type wordt gedaan. -/
  | gewoonGebruik
  /-- Lid 2 b: wijkt af van het monster of model, of van de proefversie of voorvertoning. -/
  | monsterOfProefversie
  /-- Lid 2 c: toebehoren die de koper redelijkerwijs mag verwachten. -/
  | verwachtToebehoren
  /-- Lid 2 d: hoeveelheid of kenmerken die normaal zijn en die de koper mag verwachten. `alleenDoor`: hij verwachtte het alleen door deze publieke mededeling. -/
  | normaleKenmerken (alleenDoor : Option PubliekeMededeling)
  /-- Lid 4: een nodige (beveiligings)update is niet gemeld of geleverd in de tijd dat de koper die mocht verwachten. -/
  | nodigeUpdate
  /-- Lid 5: de update was er, maar is niet geïnstalleerd. -/
  | updateNietGeinstalleerd (n : NietGeinstalleerd)
  /-- Art. 7:18a lid 1 en 7:50af lid 1: verkeerd geïnstalleerd of geïntegreerd. a: door of onder verantwoordelijkheid van de verkoper; b: door de koper, wegens slechte instructies (bij digitale elementen ook van de leverancier daarvan). -/
  | installatie (doorVerkoper slechteInstructies : Bool)
  deriving DecidableEq, Repr

/-- Eén afwijking, met wat daarover bij het sluiten is gezegd. -/
@[artikel "7:18" 6, artikel "7:50ae" 6]
structure Conformiteitsgebrek where
  soort : Gebreksoort
  /-- Lid 6: de koper werd er uitdrukkelijk op gewezen dat dit kenmerk afweek. -/
  uitdrukkelijkGewezen : Bool := false
  /-- Lid 6: hij aanvaardde die afwijking uitdrukkelijk en afzonderlijk. -/
  afzonderlijkAanvaard : Bool := false
  deriving DecidableEq, Repr

namespace Conformiteitsgebrek

/-- Hoort de eis bij lid 2 of lid 4, dus bij wat ook zonder afspraak geldt? Alleen daarvan kan met aanvaarding worden afgeweken (lid 6). -/
@[artikel "7:18" 6, artikel "7:50ae" 6]
def objectieveEis (g : Conformiteitsgebrek) : Bool := match g.soort with
  | .gewoonGebruik | .monsterOfProefversie | .verwachtToebehoren | .normaleKenmerken _ | .nodigeUpdate | .updateNietGeinstalleerd _ => true
  | _ => false

/-- Is er door deze afwijking geen overeenstemming met de overeenkomst? -/
@[artikel "7:18" 1, artikel "7:18" 2, artikel "7:18" 4, artikel "7:18" 5, artikel "7:18" 6, artikel "7:18a" 1, artikel "7:50ad" 1, artikel "7:50ad" 2, artikel "7:50ae" 1, artikel "7:50ae" 2, artikel "7:50ae" 4, artikel "7:50ae" 5, artikel "7:50ae" 6, artikel "7:50af" 1]
def telt (g : Conformiteitsgebrek) : Bool := !(g.objectieveEis && g.uitdrukkelijkGewezen && g.afzonderlijkAanvaard) && match g.soort with
  | .gewenstGebruik a => a
  | .oudereVersie anders => !anders
  | .normaleKenmerken m => m.all (·.bindt)
  | .updateNietGeinstalleerd n => !n.bevrijdt
  | .installatie v i => v || i
  | _ => true

end Conformiteitsgebrek

/-- **"Dit toestel krijgt geen updates meer" moet de verkoper apart laten accepteren.** Een zin in de algemene voorwaarden helpt niet. Van wat echt is afgesproken, komt hij ook met een handtekening niet af; dan had hij iets anders moeten afspreken. -/
theorem art7_18_lid6_updates : (Conformiteitsgebrek.mk .nodigeUpdate true true).telt = false ∧ (Conformiteitsgebrek.mk .nodigeUpdate true false).telt = true ∧ (Conformiteitsgebrek.mk .nodigeUpdate false true).telt = true ∧ (Conformiteitsgebrek.mk .overeengekomenUpdates true true).telt = true ∧
    [Gebreksoort.gewoonGebruik, .monsterOfProefversie, .verwachtToebehoren, .normaleKenmerken none].map (fun s => ((Conformiteitsgebrek.mk s true true).telt, (Conformiteitsgebrek.mk s false false).telt)) = [(false, true), (false, true), (false, true), (false, true)] ∧
    [Gebreksoort.overeengekomenKenmerk, .gewenstGebruik true, .overeengekomenToebehoren].map (fun s => (Conformiteitsgebrek.mk s true true).telt) = [true, true, true] := by decide

/-- **De verkoper is ook gebonden aan de reclame van de fabrikant, tenzij hij die niet kon kennen, zij was rechtgezet of zij niets uitmaakte.** -/
theorem art7_18_lid3_reclame (a b c : Bool) : (Conformiteitsgebrek.mk (.normaleKenmerken (some ⟨a, b, c⟩)) false false).telt = (!a && !b && !c) := by cases a <;> cases b <;> cases c <;> rfl

/-- **Wie de updates negeert, heeft daarna zelf een probleem, als hij was gewaarschuwd.** Zwijgt de verkoper over de gevolgen, deugt de handleiding niet of had het toestel ook een ander gebrek, dan blijft de verkoper aansprakelijk. -/
theorem art7_18_lid5_updates : (Conformiteitsgebrek.mk (.updateNietGeinstalleerd {}) false false).telt = false ∧ (Conformiteitsgebrek.mk (.updateNietGeinstalleerd { geinformeerd := false }) false false).telt = true ∧
    (Conformiteitsgebrek.mk (.updateNietGeinstalleerd { slechteInstructies := true }) false false).telt = true ∧ (Conformiteitsgebrek.mk (.updateNietGeinstalleerd { uitsluitendDaardoor := false }) false false).telt = true ∧
    (Conformiteitsgebrek.mk (.updateNietGeinstalleerd { redelijkeTermijnVoorbij := false }) false false).telt = true := by decide

/-- **Een keuken die de monteur scheef ophing, is een gebrekkige keuken; hing de koper hem zelf scheef op, dan alleen als de handleiding niet deugde.** Een wens die de koper voor zich hield, telt niet mee, en een oude versie van een programma alleen als dat zo was afgesproken. -/
theorem art7_18a_keuken : (Conformiteitsgebrek.mk (.installatie true false) false false).telt = true ∧ (Conformiteitsgebrek.mk (.installatie false true) false false).telt = true ∧ (Conformiteitsgebrek.mk (.installatie false false) false false).telt = false ∧
    (Conformiteitsgebrek.mk (.gewenstGebruik false) false false).telt = false ∧ (Conformiteitsgebrek.mk (.oudereVersie true) false false).telt = false ∧ (Conformiteitsgebrek.mk (.oudereVersie false) false false).telt = true := by decide

/-- Art. 7:17 en 7:18: kan een consument zich erop beroepen dat de zaak niet aan de overeenkomst beantwoordt? Leeskeuze: dat hij de afwijking kende (art. 7:17 lid 5), staat aan een gebrek volgens art. 7:18 en 7:18a niet in de weg; daar is uitdrukkelijke aanvaarding voor nodig (art. 7:18 lid 6). -/
@[artikel "7:17" 5, artikel "7:18" 1, artikel "7:18" 6]
def consumentBeroep (g : Geleverd) (gebreken : List Conformiteitsgebrek) : Bool := g.beroep || gebreken.any (·.telt)

/-- **Een zichtbare kras die de verkoper niet noemde.** Een bedrijf dat haar zag, kan niet klagen. Voor een consument spreken art. 7:17 lid 5 en 7:18 lid 6 elkaar tegen: naar het eerste is hij te laat, naar het tweede niet, want hij heeft de kras niet uitdrukkelijk en apart aanvaard. -/
theorem art7_18_lid6_botst : let kras : Geleverd := { verwachteEigenschappen := false, koperBekend := true }; let gebrek : Conformiteitsgebrek := ⟨.normaleKenmerken none, false, false⟩
    kras.beroep = false ∧ gebrek.telt = true ∧ consumentBeroep kras [gebrek] = true ∧ consumentBeroep kras [{ gebrek with uitdrukkelijkGewezen := true, afzonderlijkAanvaard := true }] = false := by decide

/-! ## Wie moet het bewijzen (art. 7:18a lid 2) -/

/-- Wanneer een afwijking zich toonde (art. 7:18a lid 2 en 7:50af lid 3). -/
@[artikel "7:18a" 2, artikel "7:50af" 3]
def binnenJaarGebleken (geleverd gebleken : Dag) : Bool := decide (gebleken ≤ jarenLater geleverd 1)

/-- Art. 7:18a lid 2: wordt bij een consumentenkoop vermoed dat de zaak al bij de aflevering niet goed was? `aardVerzet`: de aard van de zaak of van de afwijking verzet zich, zoals bij verse melk. -/
@[artikel "7:18a" 2]
def art7_18a_vermoeden (afgeleverd gebleken : Dag) (aardVerzet verkoperBewijstAnders : Bool) : Bool := binnenJaarGebleken afgeleverd gebleken && !aardVerzet && !verkoperBewijstAnders

/-- **Gaat een telefoon binnen een jaar stuk, dan moet de winkel bewijzen dat dat door de klant komt.** Gekocht op 2 maart 2026: tot en met 2 maart 2027. Daarna moet de klant het bewijzen, maar zijn rechten houdt hij. -/
theorem art7_18a_telefoon (a g : Dag) (v : Bool) : let k := Datum.nr ⟨2026, 3, 2⟩
    art7_18a_vermoeden k (Datum.nr ⟨2027, 3, 2⟩) false false = true ∧ art7_18a_vermoeden k (Datum.nr ⟨2027, 3, 3⟩) false false = false ∧ art7_18a_vermoeden a g true v = false ∧ art7_18a_vermoeden a g v true = false :=
  ⟨by decide +kernel, by decide +kernel, by simp [art7_18a_vermoeden], by simp [art7_18a_vermoeden]⟩

/-! ## Executoriale verkoop (art. 7:19) -/

/-- Een verkoop om een schuld te verhalen (art. 7:19). -/
@[artikel "7:19" 1, artikel "7:19" 2]
inductive Executieverkoop where
  /-- Lid 1. -/
  | executoriaal
  /-- Lid 2: parate executie, zoals door een pandhouder. `koperWist`: de koper wist dat of had het moeten weten. -/
  | parateExecutie (koperWist : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:19: kan de koper zich nog op een verkeerde last of op een gebrek beroepen? Na executie alleen als de verkoper het wist. Bij consumentenkoop na parate executie wel op een gebrek, maar niet op een last. -/
@[artikel "7:19" 1, artikel "7:19" 2]
def Executieverkoop.beroep (e : Executieverkoop) (verkoperWist consumentenkoop overLast : Bool) : Bool := verkoperWist || match e with
  | .executoriaal => false
  | .parateExecutie wist => !wist || (consumentenkoop && !overLast)

/-- **Op een executieveiling koop je de auto zoals hij is, tenzij de verkoper het gebrek kende.** Verkoopt de pandhouder zelf aan een consument, dan houdt die zijn rechten bij een gebrek, maar niet bij een pandrecht of beslag dat er nog op rust. -/
theorem art7_19_veiling (c l : Bool) : Executieverkoop.executoriaal.beroep false c l = false ∧ Executieverkoop.executoriaal.beroep true c l = true ∧ (Executieverkoop.parateExecutie true).beroep false true false = true ∧ (Executieverkoop.parateExecutie true).beroep false true true = false ∧
    (Executieverkoop.parateExecutie true).beroep false false l = false ∧ (Executieverkoop.parateExecutie false).beroep false c l = true := by cases c <;> cases l <;> decide

end Wetgeving.BurgerlijkWetboek
