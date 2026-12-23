import Basis.Verwijzing
/-!
# Algemene verordening gegevensbescherming, art. 5, 6 en 9: bewaren van de bedrijfsadministratie

Bron: Verordening (EU) 2016/679, Nederlandse tekst (CELEX 32016R0679), opgehaald bij het
Publicatiebureau van de EU. Latere rectificaties zijn niet verwerkt.
<https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:32016R0679>

APV 3:17 lid 2 c eist dat de bedrijfsadministratie "met inachtneming van de wettelijke termijnen" wordt
bewaard. De minimumtermijn staat in art. 2:10 BW; de AVG geeft de bovengrens, zonder getal.
-/

namespace Wetgeving.AVG

/-- Een gegeven in de administratie van APV 3:17 lid 2 b. -/
structure Gegeven where
  /-- Herleidbaar tot een persoon. -/
  persoonsgegeven : Bool
  /-- Art. 9 lid 1: onder meer gezondheid, seksueel gedrag of seksuele gerichtheid. -/
  bijzonder : Bool := false
  /-- Art. 6 lid 1: een van de grondslagen a–f geldt. Voor de verplichte administratie is dat onder c
  (wettelijke verplichting). -/
  grondslag : Bool
  /-- Art. 9 lid 2: een van de uitzonderingen a–j geldt. -/
  uitzonderingBijzonder : Bool := false
  /-- Art. 5 lid 1 e: de identificeerbare vorm is op dit moment nog noodzakelijk voor het doel. -/
  nogNoodzakelijk : Bool
  deriving DecidableEq, Repr

/-- Art. 5 lid 1 e, 6 lid 1 en 9: het gegeven mag (nog) herleidbaar worden bewaard. -/
@[artikel "5" 1]
def magBewaren (g : Gegeven) : Bool :=
  !g.persoonsgegeven ||
    (g.grondslag && (!g.bijzonder || g.uitzonderingBijzonder) && g.nogNoodzakelijk)

/-- **Koppelpunt APV 3:17 lid 2 c**: de administratie bevat geen gegevens die al gewist of
geanonimiseerd hadden moeten zijn. Samen met `BurgerlijkWetboek.art2_10_bewaringNageleefd`. -/
def bewaringNageleefd (administratie : List Gegeven) : Bool := administratie.all magBewaren

/-- De grondslag van de APV-administratieplicht volstaat niet voor bijzondere gegevens: daarvoor is ook
een uitzondering van art. 9 lid 2 nodig. Dat raakt de documentatie over zelfredzaamheid (APV 3:17
lid 2 b onder 3) zodra die iets over gezondheid of seksueel gedrag zegt. -/
theorem bijzonder_vraagtUitzondering (g : Gegeven) (hp : g.persoonsgegeven = true)
    (hb : g.bijzonder = true) (hu : g.uitzonderingBijzonder = false) : magBewaren g = false := by
  simp [magBewaren, hp, hb, hu]

end Wetgeving.AVG
