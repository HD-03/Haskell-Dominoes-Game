{- 
   DomsMatch: code to play a dominoes match between two players.
   
   The top level function is domsMatch - it takes five arguments:
       games - the number of games to play
       target - the target score to reach
       player1, player2 - two DomsPlayer functions, representing the two players
       seed - an integer to seed the random number generator
   The function returns a pair showing how many games were won by each player.

   The functions of type DomsPlayer must take four arguments:
       The current Hand
       The current Board
       The Player (which will be one of P1 or P2)
       The current Scores
   The function returns a tuple containing the Domino to play and End to play it on.

   Stub with types provided by Emma Norling (October 2023).

   You should add your functions and any additional types that you require to your own copy of
   this file. Before you submit, make sure you update this header documentation to remove these
   instructions and replace them with authorship details and a brief summary of the file contents.

   Similarly, remember you will be assessed not *just* on correctness, but also code style,
   including (but not limited to) sensible naming, good functional decomposition, good layout,
   and good comments.
 -}

module DomsMatch where
    import System.Random
    import Data.List
    import Data.Ord (comparing)


    -- types used in this module
    type Domino = (Int, Int) -- a single domino
    {- Board data type: either an empty board (InitState) or the current state as represented by
        * the left-most domino (such that in the tuple (x,y), x represents the left-most pips)
        * the right-most domino (such that in the tuple (x,y), y represents the right-most pips)
        * the history of moves in the round so far
     -}
    data Board = InitState | State Domino Domino History deriving (Eq, Show)
    {- History should contain the *full* list of dominos played so far, from leftmost to
       rightmost, together with which player played that move and when they played it
     -}
    type History = [(Domino, Player, MoveNum)]
    data Player = P1 | P2 deriving (Eq, Show)
    data End = L | R deriving (Eq, Show)
    type Scores = (Int, Int) -- P1’s score, P2’s score
    type MoveNum = Int
    type Hand = [Domino]
    type Score = Int

    {- DomsPlayer is a function that given a Hand, Board, Player and Scores will decide
       which domino to play where. The Player information can be used to "remember" which
       moves in the History of the Board were played by self and which by opponent
     -}
    type DomsPlayer = Hand -> Board -> Player -> Scores -> (Domino, End)

    {- domSet: a full set of dominoes, unshuffled -}
    domSet = [ (l,r) | l <- [0..6], r <- [0..l] ]

    {- shuffleDoms: returns a shuffled set of dominoes, given a number generator
       It works by generating a random list of numbers, zipping this list together
       with the ordered set of dominos, sorting the resulting pairs based on the random
       numbers that were generated, then outputting the dominos from the resulting list.
     -}
    shuffleDoms :: StdGen -> [Domino]
    shuffleDoms gen = [ d | (r,d) <- sort (zip (randoms gen :: [Int]) domSet)]

    {- domsMatch: play a match of n games between two players,
        given a seed for the random number generator
       input: number of games to play, number of dominos in hand at start of each game,
              target score for each game, functions to determine the next move for each
              of the players, seed for random number generator
       output: a pair of integers, indicating the number of games won by each player
     -}
    domsMatch :: Int -> Int -> Int -> DomsPlayer -> DomsPlayer -> Int -> (Int, Int)
    domsMatch games handSize target p1 p2 seed
        = domsGames games p1 p2 (mkStdGen seed) (0, 0)
          where
          domsGames 0 _  _  _   wins               = wins
          domsGames n p1 p2 gen (p1_wins, p2_wins)
            = domsGames (n-1) p1 p2 gen2 updatedScore
              where
              updatedScore
                | playGame handSize target p1 p2 (if odd n then P1 else P2) gen1 == P1 = (p1_wins+1,p2_wins)
                | otherwise                                            = (p1_wins, p2_wins+1)
              (gen1, gen2) = split gen
              {- Note: the line above is how you split a single generator to get two generators.
                 Each generator will produce a different set of pseudo-random numbers, but a given
                 seed will always produce the same sets of random numbers.
               -}

    {- playGame: play a single game (where winner is determined by a player reaching
          target exactly) between two players
       input: functions to determine the next move for each of the players, player to have
              first go, random number generator 
       output: the winning player
     -}
    playGame :: Int -> Int -> DomsPlayer -> DomsPlayer -> Player -> StdGen -> Player
    playGame handSize target p1 p2 firstPlayer gen
        = playGame' p1 p2 firstPlayer gen (0, 0)
          where
          playGame' p1 p2 firstPlayer gen (s1, s2)
            | s1 == target = P1
            | s2 == target = P2
            | otherwise   
                = let
                      newScores = playDomsRound handSize target p1 p2 firstPlayer currentG (s1, s2)
                      (currentG, nextG) = split gen
                  in
                  playGame' p1 p2 (if firstPlayer == P1 then P2 else P1) nextG newScores

    {- playDomsRound: given the starting hand size, two dominos players, the player to go first,
        the score at the start of the round, and the random number generator, returns the score at
        the end of the round.
        To complete a round, turns are played until either one player reaches the target or both
        players are blocked.
     -}
    playDomsRound :: Int -> Int -> DomsPlayer -> DomsPlayer -> Player -> StdGen -> (Int, Int) -> (Int, Int)
    playDomsRound handSize target p1 p2 first gen scores
        = playDomsRound' p1 p2 first (hand1, hand2, InitState, scores)
          where
          -- shuffle the dominoes and generate the initial hands
          shuffled = shuffleDoms gen
          hand1 = take handSize shuffled
          hand2 = take handSize (drop handSize shuffled)
          {- playDomsRound' recursively alternates between each player, keeping track of the game state
             (each player's hand, the board, the scores) until both players are blocked -}
          playDomsRound' p1 p2 turn gameState@(hand1, hand2, board, (score1,score2))
            | (score1 == target) || (score2 == target) || (p1_blocked && p2_blocked) = (score1,score2)
            | turn == P1 && p1_blocked = playDomsRound' p1 p2 P2 gameState
            | turn == P2 && p2_blocked = playDomsRound' p1 p2 P1 gameState
            | turn == P1               = playDomsRound' p1 p2 P2 newGameState
            | otherwise                = playDomsRound' p1 p2 P1 newGameState
              where
              p1_blocked = blocked hand1 board
              p2_blocked = blocked hand2 board
              (domino, end)          -- get next move from appropriate player
                  | turn == P1 = p1 hand1 board turn (score1, score2)
                  | turn == P2 = p2 hand2 board turn (score1, score2)
                                     -- attempt to play this move
              maybeBoard             -- try to play domino at end as returned by the player
                  | turn == P1 && not (elem domino hand1) = Nothing -- can't play a domino you don't have!
                  | turn == P2 && not (elem domino hand2) = Nothing
                  | otherwise = playDom turn domino board end
              newGameState           -- if successful update board state (exit with error otherwise)
                 | maybeBoard == Nothing = error ("Player " ++ show turn ++ " attempted to play an invalid move.")
                 | otherwise             = (newHand1, newHand2, newBoard,
                                              (limitScore score1 newScore1, limitScore score2 newScore2))
              (newHand1, newHand2)   -- remove the domino that was just played
                 | turn == P1 = (hand1\\[domino], hand2)
                 | turn == P2 = (hand1, hand2\\[domino])
              score = scoreBoard newBoard (newHand1 == [] || newHand2 == [])
              (newScore1, newScore2) -- work out updated scores
                 | turn == P1 = (score1+score,score2)
                 | otherwise  = (score1,score2+score)
              limitScore old new     -- make sure new score doesn't exceed target
                 | new > target = old
                 | otherwise    = new
              Just newBoard = maybeBoard -- extract the new board from the Maybe type

    {- domInHand: check if a particular domino is contained within a hand -}
    domInHand :: Domino -> Hand -> Bool
    domInHand (l,r) hand = [ 1 | (dl, dr) <- hand, (dl == l && dr == r) || (dr == l && dl == r) ] /= []

    --This method takes in a pip value and then converts it into a score based on the threes fives rules of
    --dominoes
    calculateScore :: Int -> Int
    calculateScore score =
      case score of
        3 -> 1
        5  -> 1
        6  -> 2
        9  -> 3
        10 -> 2
        12 -> 4
        15 -> 8
        18 -> 6
        20 -> 4
        _  -> 0

    --This function looks at the current board and works out what the score for the end dominoes are.
    --if it was the last domino from the hand then it adds 1 to the score otherwise it just returns the score
    scoreBoard :: Board -> Bool -> Int
    scoreBoard InitState last = if last then 1 else 0
    scoreBoard (State (ll, lr) (rl,rr) history) last =
      let
        leftScore = if ll == lr then 2 * ll else ll
        rightScore = if rr == rl then 2 * rr else rr
        turnScore = calculateScore (leftScore + rightScore)
      in
        if last then turnScore + 1 else turnScore

    --checks to see if any domino pips in the hand can be matched with the left or right pips of the end dominoes
    --if it can then it returns False indicating that there is a domino that can be played and therefore not blocked
    --otherwise it returns True indicating that the player is blocked and cant play anything from their hand
    blocked :: Hand -> Board -> Bool
    blocked playerHand InitState = False -- if its the start of a game any card can be played so it always will return false
    blocked playerHand (State (ll, lr) (rl, rr) history) =
      not (any (available ll rr) playerHand)
      where
        available ll rr (x,y) = x == ll || x == rr || y == ll || y == rr


    --this function works out whether a domino can be played at a selected end
    --if it can be played then it returns a maybe board which is an updated board with
    --the new domino that was placed
    --if it cant be placed then it returns Nothing
    playDom :: Player -> Domino -> Board -> End -> Maybe Board
    playDom player (x, y) InitState whichEnd = Just (State (x, y) (x, y) [((x, y), player, 1)])
    playDom player (x, y) (State (ll, lr) (rl, rr) history) whichEnd =
          --working out what the move number should be for the next domino placement
          let currentMoveNum = length history + 1
          in if whichEnd == L then
               if x == ll
               then Just (State (x, y) (rl, rr) (((x, y), player, currentMoveNum):history))
               else if y == ll
                    then Just (State (y, x) (rl, rr) (((x, y), player, currentMoveNum):history))
                    else Nothing
             else
               if x == rr
               then Just (State (ll, lr) (x, y) (((x, y), player, currentMoveNum):history))
               else if y == rr
                    then Just (State (ll, lr) (y, x) (((x, y), player, currentMoveNum):history))
                    else Nothing

    --takes the domino with and end and works out what the score of playing that move would be.
    --it returns the tuple with a domino, end and the score that playing that move would give
    scoreOfDomino :: Domino -> End -> Board -> [(Domino, End, Score)]
    scoreOfDomino (x, y) whichEnd InitState = [((x, y), whichEnd, 0)]
    scoreOfDomino (x, y) whichEnd (State (ll,lr) (rl,rr) history) =
                if whichEnd == L then
                  if x == ll then
                    let
                      leftScore = if x == y then 2 * y else y
                      rightScore = if rr == rl then 2 * rr else rr
                    in [((x, y), L, calculateScore (leftScore + rightScore))]

                  else if y == ll then
                     let
                       leftScore = if x == y then 2 * x else x
                       rightScore = if rr == rl then 2 * rr else rr
                     in [((x, y), L, calculateScore (leftScore + rightScore))]
                  else []


                    else
                      if x == rr then
                        let
                          leftScore = if ll == lr then 2 * ll else ll
                          rightScore = if x == y then 2 * y else y
                        in [((x, y), R, calculateScore (leftScore + rightScore))]

                      else if y == rr then
                         let
                           leftScore = if ll == lr then 2 * ll else ll
                           rightScore = if x == y then 2 * x else x
                         in [((x, y), R, calculateScore (leftScore + rightScore))]

                      else []

    --this finds all the possible plays a player can make on the right and left hand side given their hand
    --so it returns a pair of two lists the left list for the left hand side and the second list for the right hand
    --side
    --uses the canPlay function to check to see if a domino given an end can be placed
    --it then uses this to check it against every domino in the hand
    --and only filters out the ones which can be played on that side
    --it does this for left side and right side separately
    possPlays :: Hand -> Board -> ([Domino], [Domino])
    possPlays hand board =
      let leftOptions = filter (\leftPossible -> canPlay leftPossible L board) hand
          rightOptions = filter (\rightPossible -> canPlay rightPossible R board) hand
      in (leftOptions, rightOptions)

    --creates a list of all the dominoes a game can have
    allDominoes :: [Domino]
    allDominoes = [(x, y) | x <- [0..6], y <- [0..6], y <= x]

    --looks at the history of the board and stores the dominoes in a list
    extractPlayedDominoes :: Board -> [Domino]
    extractPlayedDominoes (State _ _ history) = map (\(domino, _, _) -> domino) history
    extractPlayedDominoes InitState = []

    --scores all the possible valid moves and puts it in a list
    --then finds the best move by selecting the element of that list where it has the highest score
    --then it just returns the domino and end of that tuple in the list
    maximumScoreStrategy :: Hand -> Board -> (Domino, End)
    maximumScoreStrategy hand board =
      let
        isValidMoves = [(d, end) | d <- hand, end <- [L, R], canPlay d end board]
        scoreOfMoves =concatMap(\(d,end) -> scoreOfDomino d end board) isValidMoves
        bestMove = maximumBy (comparing (\(_, _, score) -> score)) scoreOfMoves
        (dom, end, _) = bestMove
      in (dom, end)

    --checks to see if there are two dominoes in the hand which can be placed in succession and then
    --if there is then it returns the first one that should be placed down along with the end it should be placed at
    --otherwise it returns nothing
    checkingConsecutiveDominoes :: (Domino, End) -> Hand -> Board -> Maybe (Domino, End)
    checkingConsecutiveDominoes ((x, y), end) hand (State (ll, lr) (rl, rr) _) =
      let
        pips = if (end == L && x == ll) || (end == R && x == rl)
               then y
               else x
        handWithoutComparisonDomino = filter (/= (x, y)) hand
        matchesDomino = any (\(a, b) -> a == pips || b == pips) handWithoutComparisonDomino
      in
        if matchesDomino then
          Just ((x, y), end)
        else
          Nothing
    checkingConsecutiveDominoes _ _ _ = Nothing

    --find valid moves that can be played
    --stores all the possible consecutive dominoes options in a list
    --then it scores them all based on the first domino to place and the score that would get
    --then picks the domino which would give the highest score
    forwardThinkingStrategy :: Hand -> Board -> (Domino, End)
    forwardThinkingStrategy hand board =
      let
        isValidMoves = [(d, end) | d <- hand, end <- [L, R], canPlay d end board]
        possibleConsecutive = [selectedDomino | selectedDomino <- isValidMoves, checkingConsecutiveDominoes selectedDomino hand board /= Nothing]
        scoredMoves = map (\(domino, end) -> let
                                              scores = scoreOfDomino domino end board
                                             in
                                               if null scores then ((domino, end), 0)
                                               else ((domino, end), thirdElement (head scores))) possibleConsecutive
        highestScoreDomino = foldr (\(dominoMove, score) acc -> if score > snd acc then (dominoMove, score) else acc) (((-1,-1), L), 0) scoredMoves
        thirdElement (_, _, x) = x
      in
        if null scoredMoves then
          ((-1,-1), L)
        else
          fst highestScoreDomino

    --gets all dominoes and then removes the hand dominoes and the dominoes that have been already been played on the
    --board to get a list of dominoes that the opponent could have
    possibleOpponentCards :: Board -> Hand -> [Domino]
    possibleOpponentCards board hand = allDominoes \\ (hand ++ extractPlayedDominoes board)

    --chooses a domino which has the least chance of the opponent haveing a domino which can be played with it
    blockingStrategy :: Board -> Hand -> (Domino, End)
    blockingStrategy board hand =
        let
            possibleOpponentHand = possibleOpponentCards board hand
            (leftPlayable, rightPlayable) = possPlays hand board
            bestDomino = if possibleOpponentHand /= []
                         then chooseBlockingDomino leftPlayable rightPlayable possibleOpponentHand
                         else (-1,-1)
        in
            if bestDomino `elem` leftPlayable then (bestDomino, L)
            else if bestDomino `elem` rightPlayable then (bestDomino, R)
            else ((-1,-1), L)


    --calculates how often each pip value has been used and then returns a list of pairs where the first
    --value is the pip value and the second is how frequent that pip value was
    calculatePipFrequency :: [Domino] -> [(Int, Int)]
    calculatePipFrequency hand =
        let pips = concatMap (\(a,b) -> [a,b]) hand
        in map (\x -> (x, length (filter (== x) pips))) pips

    --based off of the pairs of pips and its frequency we score the dominoes. for example if a domino was (3,4)
    --and 3 has been seen 2 times and 4 has been seen 5 times then the score for that domino would
    --be 2+5 giving 7
    scoreDomino :: Domino -> [(Int, Int)] -> Int
    scoreDomino (a, b) frequencies =
        let
            scoreForPip pip = let
                                filteredPips = filter (\(p, _) -> p == pip) frequencies
                              in
                                if null filteredPips then 0
                                else snd (head filteredPips)
        in scoreForPip a + scoreForPip b

    --chooses the domino that gives the lowest score since there is a lower chance of the opponent having that domino
    chooseBlockingDomino :: [Domino] -> [Domino] -> [Domino] -> Domino
    chooseBlockingDomino leftPlayable rightPlayable possibleOpponentHand =
        let
            combinedPlayable = leftPlayable ++ rightPlayable
            pipFrequency = calculatePipFrequency possibleOpponentHand
            sortedDominoes = sortBy (flip (comparing (`scoreDomino` pipFrequency))) combinedPlayable
        in
            if sortedDominoes == [] then
              (-1,-1)
            else
              head sortedDominoes -- Assumes there is at least one domino to play

    --works out if certain conditions are met for the blocking strategy to be used
    --if it returns True then that means that the conditions were met
    useBlockingStrategy :: Hand -> Board -> Player -> Scores -> Bool
    useBlockingStrategy hand board player scores =
        let
            numOfDominoesLeft = length(possibleOpponentCards board hand)
            dominoSet = allDominoes
            dominoesLeftThreshold = floor (fromIntegral (length dominoSet) * 0.6)
            handSize = length hand
            lateGamePercentage = 0.6
            lateGameThreshold = floor (fromIntegral handSize * lateGamePercentage)
            (p1Score, p2Score) = scores
            scoreGap = abs (p1Score - p2Score)
            isLateGame = handSize <= lateGameThreshold
            dominantPosition = if player == P1 then p1Score > p2Score else p2Score > p1Score
        in
            dominantPosition && scoreGap > 7 && numOfDominoesLeft < dominoesLeftThreshold

    --this works out whether a domino can be placed on any end of the board and returns True if it can
    canPlay :: Domino -> End -> Board -> Bool
    canPlay (x, y) whichEnd InitState = True
    canPlay (x, y) whichEnd (State (ll, lr) (rl, rr) history) =
      if whichEnd == L then
        if x == ll || y == ll then True else False
      else
        if x == rr || y == rr then True else False

    --creates a list of valid moves and plays the first one
    simplePlayer :: DomsPlayer
    simplePlayer hand board player scores =
        let isValidMoves = [(d, end) | d <- hand, end <- [L, R], canPlay d end board]
        in head isValidMoves

    -- gets the best domino from all strategies.
    --uses conditions to decide which strategy is best to play
    --given different scenarios in different rounds different strategies will be used
    smartPlayer :: DomsPlayer
    smartPlayer hand board player scores =
      let
        dominoFromStrategy1 = forwardThinkingStrategy hand board
        dominoFromStrategy2 = maximumScoreStrategy hand board
        dominoFromStrategy3 = blockingStrategy board hand
        defaultDomino = ((-1, -1), L)
        (domino1, end1) = dominoFromStrategy1
        (domino2, end2) = dominoFromStrategy2
        (domino3, end3) = dominoFromStrategy3
        shouldUseBlockingStrategy = useBlockingStrategy hand board player scores
        (_, _, score1) = head (scoreOfDomino domino1 end1 board)
        (_, _, score2) = head (scoreOfDomino domino2 end2 board)
      in
        if score2 >= 3 then
          dominoFromStrategy2
        else if (shouldUseBlockingStrategy && dominoFromStrategy3 /= defaultDomino) then
          dominoFromStrategy3
        else if dominoFromStrategy1 /= defaultDomino then
          dominoFromStrategy1
        else
            dominoFromStrategy2


