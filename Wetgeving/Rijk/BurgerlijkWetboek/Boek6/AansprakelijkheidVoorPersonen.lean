import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnrechtmatigeDaadGevolgen

/-!
# Burgerlijk Wetboek Boek 6: aansprakelijkheid voor personen (art. 6:169–6:172)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

"Een fout" is hier een onrechtmatige daad die de dader kan worden toegerekend (`OnrechtmatigeDaad.fout`).
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een fout: een onrechtmatige gedraging die de dader zelf kan worden toegerekend. -/
@[artikel "6:169" 2, artikel "6:170" 1]
def OnrechtmatigeDaad.fout (o : OnrechtmatigeDaad) : Bool := art6_162_lid2_onrechtmatig o.gedraging && o.dader.toerekenbaar o.op

/-! ## Ouders en voogden (art. 6:169) -/

/-- Art. 6:169: is wie het ouderlijk gezag of de voogdij uitoefent, aansprakelijk voor de schade van een derde? Onder de veertien: voor elk doen dat het kind zonder zijn leeftijd als onrechtmatige daad was toe te rekenen. Van veertien en vijftien:
voor een fout, "tenzij hem niet kan worden verweten dat hij de gedraging van het kind niet heeft belet" (`nietTeVerwijten`). Vanaf zestien niet op grond van dit artikel. Steeds "voor schade", en alleen als de geschonden norm daartegen beschermt (art. 6:163). -/
@[artikel "6:169" 1, artikel "6:169" 2]
def OnrechtmatigeDaad.ouderAansprakelijk (o : OnrechtmatigeDaad) (nietTeVerwijten : Bool) : Bool :=
  o.schade && o.normBeschermtHiertegen &&
    if !o.dader.geboren.leeftijdBereikt o.op 14 then o.dader.doen && art6_162_lid2_onrechtmatig o.gedraging && o.dader.toerekenbaarLosVanLeeftijd
    else if !o.dader.geboren.leeftijdBereikt o.op 16 then o.fout && !nietTeVerwijten
    else false

/-- **Een bal door de ruit, naar leeftijd.** Is het kind dertien, dan betalen alleen de ouders, wat zij ook deden om het te voorkomen. Is het vijftien, dan betaalt het kind en ook de ouder die beter had moeten opletten. Vanaf zestien betaalt alleen het kind. -/
theorem art6_169_leeftijden (n : Bool) : let ruit (jaar : Nat) : OnrechtmatigeDaad := { gedraging := { inbreukOpRecht := true }, dader := { geboren := ⟨jaar, 1, 1⟩ }, op := ⟨2026, 6, 1⟩ }
    ((ruit 2013).vergoedingsplicht, (ruit 2013).ouderAansprakelijk n) = (false, true) ∧ ((ruit 2011).vergoedingsplicht, (ruit 2011).ouderAansprakelijk n) = (true, !n) ∧
    ((ruit 2010).vergoedingsplicht, (ruit 2010).ouderAansprakelijk n) = (true, false) := by cases n <;> decide

/-- **De ouder betaalt nooit voor iets waarvoor het kind, leeftijd daargelaten, zelf niet had hoeven betalen.** Geen schade of een norm die daar niet tegen beschermt (art. 6:163), dan ook geen aansprakelijke ouder. Vanaf veertien moet het kind ook werkelijk zelf aansprakelijk zijn. -/
theorem art6_169_nietMeerDanHetKind (o : OnrechtmatigeDaad) (n : Bool) (h : o.ouderAansprakelijk n = true) :
    (art6_162_lid1_schadevergoeding o.gedraging o.dader.toerekenbaarLosVanLeeftijd o.schade && o.normBeschermtHiertegen) = true ∧ (o.dader.geboren.leeftijdBereikt o.op 14 = true → o.vergoedingsplicht = true) := by
  revert h
  simp only [OnrechtmatigeDaad.ouderAansprakelijk, OnrechtmatigeDaad.fout, OnrechtmatigeDaad.vergoedingsplicht, art6_162_lid1_schadevergoeding, Dader.toerekenbaar]
  cases o.schade <;> cases o.normBeschermtHiertegen <;> cases art6_162_lid2_onrechtmatig o.gedraging <;> cases o.dader.toerekenbaarLosVanLeeftijd <;> cases o.dader.geboren.leeftijdBereikt o.op 14 <;> simp

/-- **Laat een kind van tien iets na, dan betaalt niemand op deze grond**: art. 6:169 lid 1 gaat alleen over een doen. -/
theorem art6_169_nalaten (g : Gedraging) (d : Dader) (op : Datum) (n : Bool) (h : d.geboren.leeftijdBereikt op 14 = false) (hd : d.doen = false) :
    (OnrechtmatigeDaad.mk g d op true true).vergoedingsplicht = false ∧ (OnrechtmatigeDaad.mk g d op true true).ouderAansprakelijk n = false := by
  simp [OnrechtmatigeDaad.vergoedingsplicht, art6_162_lid1_schadevergoeding, Dader.toerekenbaar, OnrechtmatigeDaad.ouderAansprakelijk, h, hd]

/-! ## Werkgevers en opdrachtgevers (art. 6:170 en 6:171) -/

/-- Voor wie een ondergeschikte werkt (art. 6:170 lid 1 en 2). -/
@[artikel "6:170" 1, artikel "6:170" 2]
inductive Werkverband where
  /-- Voor een bedrijf, een beroep of een rechtspersoon. `kansVergroot`: de opdracht tot de taak vergrootte de kans op de fout; `zeggenschap`: over de gedragingen waarin de fout was gelegen. -/
  | zakelijk (kansVergroot zeggenschap : Bool)
  /-- Lid 2: voor een natuurlijke persoon, niet voor diens beroep of bedrijf, zoals een oppas. `terVervullingTaak`: de fout is begaan bij het vervullen van de opgedragen taak. -/
  | particulier (kansVergroot zeggenschap terVervullingTaak : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:170 lid 1 en 2: is degene in wiens dienst hij staat, aansprakelijk voor een fout van de ondergeschikte? `schadeDoorFout`: er is schade door een fout, en de geschonden norm beschermt daartegen (art. 6:163); zie `OnrechtmatigeDaad.vergoedingsplicht`. -/
@[artikel "6:170" 1, artikel "6:170" 2]
def Werkverband.aansprakelijk (w : Werkverband) (schadeDoorFout : Bool) : Bool := schadeDoorFout && match w with
  | .zakelijk k z => k && z
  | .particulier k z t => k && z && t

/-- **Steelt de schoonmaker bij een klant, dan betaalt het schoonmaakbedrijf; steelt de hulp van een particulier bij de buren, dan betaalt die niet**: stelen is geen vervulling van de taak. -/
theorem art6_170_schoonmaker : (Werkverband.zakelijk true true).aansprakelijk true = true ∧ (Werkverband.particulier true true false).aansprakelijk true = false ∧ (Werkverband.particulier true true true).aansprakelijk true = true ∧
    (Werkverband.zakelijk false true).aansprakelijk true = false := by decide

/-- Art. 6:170 lid 3: het deel dat de ondergeschikte in de onderlinge verhouding draagt, als beiden aansprakelijk zijn. Niets, tenzij de schade het gevolg is van zijn opzet of bewuste roekeloosheid, of uit de omstandigheden iets anders volgt. Nooit meer dan de hele schade. -/
@[artikel "6:170" 3]
def art6_170_lid3_deelOndergeschikte (schade : Nat) (opzetOfBewusteRoekeloosheid : Bool) (deelBijOpzet : Nat) (andersUitOmstandigheden : Option Nat := none) : Nat :=
  min schade (andersUitOmstandigheden.getD (if opzetOfBewusteRoekeloosheid then deelBijOpzet else 0))

/-- Art. 6:168 lid 2: moet de ondergeschikte zelf de schade vergoeden? Weigert de rechter een verbod omdat de gedraging moet worden geduld, dan niet, maar alleen "in het geval van artikel 170": als degene in wiens dienst hij staat, voor zijn fout aansprakelijk is. -/
@[artikel "6:168" 2]
def art6_168_lid2_ondergeschikte (o : OnrechtmatigeDaad) (w : Werkverband) (verbodGeweigerd : Bool) : Bool := o.vergoedingsplicht && !(verbodGeweigerd && w.aansprakelijk o.vergoedingsplicht)

/-- **De machinist draait niet op voor de overlast die het gemaal van de rechter mag geven**; zijn werkgever wel. Is er geen verbod geweigerd, dan is ook de machinist zelf aansprakelijk. -/
theorem art6_168_lid2_machinist (o : OnrechtmatigeDaad) (h : o.vergoedingsplicht = true) : art6_168_lid2_ondergeschikte o (.zakelijk true true) true = false ∧ (Werkverband.zakelijk true true).aansprakelijk o.vergoedingsplicht = true ∧
    ∀ w, art6_168_lid2_ondergeschikte o w false = true := by
  simp [art6_168_lid2_ondergeschikte, Werkverband.aansprakelijk, h]

/-- **Wie de overlast moet dulden, houdt altijd iemand over die de schade betaalt** (art. 6:168 lid 1, tweede zin). Handelde de hulp van een particulier buiten zijn taak, dan is die particulier niet aansprakelijk en de hulp zelf dus wel. -/
theorem art6_168_lid2_iemandBetaalt (o : OnrechtmatigeDaad) (h : o.vergoedingsplicht = true) (w : Werkverband) (v : Bool) : (art6_168_lid2_ondergeschikte o w v || w.aansprakelijk o.vergoedingsplicht) = true ∧
    art6_168_lid2_ondergeschikte o (.particulier true true false) true = true := by
  refine ⟨?_, by simp [art6_168_lid2_ondergeschikte, Werkverband.aansprakelijk, h]⟩
  simp only [art6_168_lid2_ondergeschikte, h]; cases v <;> cases w.aansprakelijk true <;> rfl

/-- **Tegenover de klant is de werknemer aansprakelijk, net als zijn baas; tegenover zijn baas niet.** De klant kan bij ieder de hele schade halen. Voor de verdeling van art. 6:102 is art. 6:170 lid 3 de andere regeling uit de wet. -/
theorem art6_170_lid3_werknemer (o : OnrechtmatigeDaad) (h : o.vergoedingsplicht = true) (s d : Nat) :
    (art6_102_verdeling 2 (art6_168_lid2_ondergeschikte o (.zakelijk true true) false && (Werkverband.zakelijk true true).aansprakelijk o.vergoedingsplicht)).map (·.teVorderen s 2) = some (s, 1) ∧
    art6_102_onderling s [1, 1] (some [art6_170_lid3_deelOndergeschikte s false d, s - art6_170_lid3_deelOndergeschikte s false d]) = [0, s] ∧ art6_170_lid3_deelOndergeschikte s true s = s := by
  simp [art6_170_lid3_deelOndergeschikte, art6_102_onderling, art6_168_lid2_ondergeschikte, Werkverband.aansprakelijk, art6_102_verdeling, VerdelingAansprakelijkheid.teVorderen, h]

/-- **De werknemer draagt nooit meer dan de hele schade**, ook niet als de omstandigheden tot een andere verdeling leiden. Die andere verdeling gaat voor, met en zonder opzet. -/
theorem art6_170_lid3_hoogstens (s d a : Nat) (z : Bool) (x : Option Nat) : art6_170_lid3_deelOndergeschikte s z d x ≤ s ∧ (a ≤ s → art6_170_lid3_deelOndergeschikte s z d (some a) = a) :=
  ⟨Nat.min_le_left _ _, fun h => Nat.min_eq_right h⟩

/-- Een niet-ondergeschikte die in opdracht werkt (art. 6:171). -/
@[artikel "6:171"]
structure Opdrachtwerk where
  /-- Hij is jegens de derde aansprakelijk voor een fout bij die werkzaamheden. -/
  zelfAansprakelijk : Bool
  /-- De werkzaamheden dienen ter uitoefening van het bedrijf van de opdrachtgever. -/
  uitoefeningBedrijfOpdrachtgever : Bool
  deriving DecidableEq, Repr

/-- Art. 6:171: is ook de opdrachtgever aansprakelijk? -/
@[artikel "6:171"]
def Opdrachtwerk.opdrachtgeverAansprakelijk (o : Opdrachtwerk) : Bool := o.zelfAansprakelijk && o.uitoefeningBedrijfOpdrachtgever

/-- **De bouwer betaalt mee voor zijn onderaannemer, de huiseigenaar niet voor zijn aannemer.** Dat verschil zit in het bedrijf, niet in de fout. -/
theorem art6_171_aannemer (f : Bool) : (Opdrachtwerk.mk f true).opdrachtgeverAansprakelijk = f ∧ (Opdrachtwerk.mk f false).opdrachtgeverAansprakelijk = false := by simp [Opdrachtwerk.opdrachtgeverAansprakelijk]

/-! ## Vertegenwoordigers (art. 6:172) -/

/-- Art. 6:172: is ook de vertegenwoordigde aansprakelijk? `foutVertegenwoordiger`: diens gedraging houdt een fout jegens de derde in, waarvoor vergoeding verschuldigd is (`OnrechtmatigeDaad.vergoedingsplicht`). `uitoefeningBevoegdheid`: de gedraging diende ter uitoefening van de bevoegdheden die de vertegenwoordiger als zodanig heeft. Boek 1 gebruikt dit voor de bewindvoerder en de mentor
(art. 1:442 en 1:455). -/
@[artikel "6:172"]
def art6_172_vertegenwoordigdeAansprakelijk (foutVertegenwoordiger uitoefeningBevoegdheid : Bool) : Bool := foutVertegenwoordiger && uitoefeningBevoegdheid

/-- **Een kind van acht kan aansprakelijk zijn voor een fout van zijn ouder als vertegenwoordiger**, al is het voor zijn eigen gedrag nooit aansprakelijk. -/
theorem art6_172_kind (o : OnrechtmatigeDaad) (f : OnrechtmatigeDaad) (hf : f.vergoedingsplicht = true) (h : o.dader.geboren.leeftijdBereikt o.op 14 = false) : art6_172_vertegenwoordigdeAansprakelijk f.vergoedingsplicht true = true ∧ o.fout = false ∧
    art6_172_vertegenwoordigdeAansprakelijk f.vergoedingsplicht false = false := by
  refine ⟨by simp [art6_172_vertegenwoordigdeAansprakelijk, hf], ?_, by simp [art6_172_vertegenwoordigdeAansprakelijk]⟩
  simp [OnrechtmatigeDaad.fout, Dader.toerekenbaar, h]

end Wetgeving.BurgerlijkWetboek
