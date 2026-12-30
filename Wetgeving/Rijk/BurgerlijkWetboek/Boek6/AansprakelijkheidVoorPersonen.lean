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
voor een fout, "tenzij hem niet kan worden verweten dat hij de gedraging van het kind niet heeft belet" (`nietTeVerwijten`). Vanaf zestien niet op grond van dit artikel. -/
@[artikel "6:169" 1, artikel "6:169" 2]
def OnrechtmatigeDaad.ouderAansprakelijk (o : OnrechtmatigeDaad) (nietTeVerwijten : Bool) : Bool :=
  if !o.dader.geboren.leeftijdBereikt o.op 14 then o.dader.doen && art6_162_lid2_onrechtmatig o.gedraging && o.dader.toerekenbaarLosVanLeeftijd
  else if !o.dader.geboren.leeftijdBereikt o.op 16 then o.fout && !nietTeVerwijten
  else false

/-- **Een bal door de ruit, naar leeftijd.** Is het kind dertien, dan betalen alleen de ouders, wat zij ook deden om het te voorkomen. Is het vijftien, dan betaalt het kind en ook de ouder die beter had moeten opletten. Vanaf zestien betaalt alleen het kind. -/
theorem art6_169_leeftijden (n : Bool) : let ruit (jaar : Nat) : OnrechtmatigeDaad := { gedraging := { inbreukOpRecht := true }, dader := { geboren := ⟨jaar, 1, 1⟩ }, op := ⟨2026, 6, 1⟩ }
    ((ruit 2013).vergoedingsplicht, (ruit 2013).ouderAansprakelijk n) = (false, true) ∧ ((ruit 2011).vergoedingsplicht, (ruit 2011).ouderAansprakelijk n) = (true, !n) ∧
    ((ruit 2010).vergoedingsplicht, (ruit 2010).ouderAansprakelijk n) = (true, false) := by cases n <;> decide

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

/-- Art. 6:170 lid 1 en 2: is degene in wiens dienst hij staat, aansprakelijk voor een fout van de ondergeschikte? -/
@[artikel "6:170" 1, artikel "6:170" 2]
def Werkverband.aansprakelijk (w : Werkverband) (fout : Bool) : Bool := fout && match w with
  | .zakelijk k z => k && z
  | .particulier k z t => k && z && t

/-- **Steelt de schoonmaker bij een klant, dan betaalt het schoonmaakbedrijf; steelt de hulp van een particulier bij de buren, dan betaalt die niet**: stelen is geen vervulling van de taak. -/
theorem art6_170_schoonmaker : (Werkverband.zakelijk true true).aansprakelijk true = true ∧ (Werkverband.particulier true true false).aansprakelijk true = false ∧ (Werkverband.particulier true true true).aansprakelijk true = true ∧
    (Werkverband.zakelijk false true).aansprakelijk true = false := by decide

/-- Art. 6:170 lid 3: het deel dat de ondergeschikte in de onderlinge verhouding draagt, als beiden aansprakelijk zijn. Niets, tenzij de schade het gevolg is van zijn opzet of bewuste roekeloosheid, of uit de omstandigheden iets anders volgt. -/
@[artikel "6:170" 3]
def art6_170_lid3_deelOndergeschikte (schade : Nat) (opzetOfBewusteRoekeloosheid : Bool) (deelBijOpzet : Nat) (andersUitOmstandigheden : Option Nat := none) : Nat :=
  andersUitOmstandigheden.getD (if opzetOfBewusteRoekeloosheid then min schade deelBijOpzet else 0)

/-- Art. 6:168 lid 2: weigert de rechter een verbod omdat de gedraging moet worden geduld, dan is de ondergeschikte voor die schade niet aansprakelijk. -/
@[artikel "6:168" 2]
def art6_168_lid2_ondergeschikte (o : OnrechtmatigeDaad) (verbodGeweigerd : Bool) : Bool := o.vergoedingsplicht && !verbodGeweigerd

/-- **De machinist draait niet op voor de overlast die het gemaal van de rechter mag geven**; zijn werkgever wel. -/
theorem art6_168_lid2_machinist (o : OnrechtmatigeDaad) (h : o.fout = true) : art6_168_lid2_ondergeschikte o true = false ∧ (Werkverband.zakelijk true true).aansprakelijk o.fout = true ∧ art6_168_lid2_ondergeschikte o false = o.vergoedingsplicht := by
  simp [art6_168_lid2_ondergeschikte, Werkverband.aansprakelijk, h]

/-- **Tegenover de klant is de werknemer aansprakelijk, tegenover zijn baas niet.** Voor de verdeling van art. 6:102 is dit de andere regeling uit de wet. -/
theorem art6_170_lid3_werknemer (s d : Nat) : art6_170_lid3_deelOndergeschikte s false d = 0 ∧ art6_102_onderling s [1, 1] (some [art6_170_lid3_deelOndergeschikte s false d, s - art6_170_lid3_deelOndergeschikte s false d]) = [0, s] ∧
    art6_170_lid3_deelOndergeschikte s true s = s := by simp [art6_170_lid3_deelOndergeschikte, art6_102_onderling]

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

/-- Art. 6:172: is ook de vertegenwoordigde aansprakelijk? `uitoefeningBevoegdheid`: de gedraging diende ter uitoefening van de bevoegdheden die de vertegenwoordiger als zodanig heeft. Boek 1 gebruikt dit voor de bewindvoerder en de mentor
(art. 1:442 en 1:455). -/
@[artikel "6:172"]
def art6_172_vertegenwoordigdeAansprakelijk (foutVertegenwoordiger uitoefeningBevoegdheid : Bool) : Bool := foutVertegenwoordiger && uitoefeningBevoegdheid

/-- **Een kind van acht kan aansprakelijk zijn voor een fout van zijn ouder als vertegenwoordiger**, al is het voor zijn eigen gedrag nooit aansprakelijk. -/
theorem art6_172_kind (o : OnrechtmatigeDaad) (f : OnrechtmatigeDaad) (hf : f.fout = true) (h : o.dader.geboren.leeftijdBereikt o.op 14 = false) : art6_172_vertegenwoordigdeAansprakelijk f.fout true = true ∧ o.fout = false ∧
    art6_172_vertegenwoordigdeAansprakelijk f.fout false = false := by
  refine ⟨by simp [art6_172_vertegenwoordigdeAansprakelijk, hf], ?_, by simp [art6_172_vertegenwoordigdeAansprakelijk]⟩
  simp [OnrechtmatigeDaad.fout, Dader.toerekenbaar, h]

end Wetgeving.BurgerlijkWetboek
